import PowerRun
import ProjectionRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Unpair

/-! Uniform breadth-first enumeration of deletion tests. Only nodes
larger than b emit tests. Keeping the smaller nodes until the final filter
makes the intermediate list lengths independent of the word. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

private def branches (b : ℕ) (X : Bits) : List Bits :=
  List.ofFn (fun i : Fin (b+1) => child X i)

private theorem branches_poly :
    ComputableInPolyTime (fun p : ℕ × Bits => branches p.1 p.2)
      (encProd encUnary encBits) (encList encBits) := by
  let U := encProd encUnary encBits
  have x := (fst U encUnary).snd'
  have b := (fst U encUnary).fst'
  have i := snd U encUnary
  have q := unary_div' (length_list' x) (unary_add' b (const 1))
  have eq (n : ℕ) : List.range n = List.ofFn (fun i : Fin n => i.val) := by
    apply List.ext_getElem <;> simp
  have aux (b : ℕ) (X : Bits) : branches b X = (List.range (b+1)).map (fun i =>
      X.take (i * (X.length / (b+1))) ++ X.drop ((i+1) * (X.length / (b+1)))) := by
    rw [eq, List.map_ofFn]
    rfl
  simp only [aux]
  exact mapWithInput (unary_range' (unary_add' (fst encUnary encBits) (const 1)))
    (listAppend' (listTakeWithInput x (unary_mul' i q))
      (listDropWithInput x (unary_mul' (unary_add' i (const 1)) q)))

private def expandTree (p : ℕ × Bits) (S : List Bits) :=
  p.2 :: S.flatMap (branches p.1)

private theorem expand_poly : ComputableInPolyTime
    (fun p : (ℕ × Bits) × List Bits => expandTree p.1 p.2)
    (encProd (encProd encUnary encBits) (encList encBits)) (encList encBits) := by
  let U := encProd encUnary encBits
  let V := encProd U (encList encBits)
  exact cons' (fst U (encList encBits)).snd' (flatMapWithInput (snd U (encList encBits))
    (branches_poly.comp ((fst V encBits).fst'.fst'.prod (snd V encBits))))

private def nodes (b d : ℕ) (X : Bits) := (expandTree (b,X))^[d] []

private theorem nodes_succ (b d : ℕ) (X : Bits) :
    nodes b (d+1) X = X :: (nodes b d X).flatMap (branches b) :=
  Function.iterate_succ_apply' _ _ _

private theorem nodes_size {b : ℕ} (hb : 1 ≤ b) (d : ℕ) (X : Bits) :
    (nodes b d X).length + 1 ≤ (b+1)^d := by
  have aux (L : List Bits) : (L.flatMap (branches b)).length = L.length * (b+1) := by
    induction L with
    | nil => simp
    | cons x L h =>
      rw [List.flatMap_cons, List.length_append,h,List.length_cons,Nat.succ_mul,Nat.add_comm]
      simp [branches]
  induction d with
  | zero => simp [nodes]
  | succ d ih =>
    rw [nodes_succ,List.length_cons,aux,pow_succ]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    rw [Nat.succ_mul]
    omega

private theorem nodes_sub (b d : ℕ) (X Y : Bits) (hy : Y ∈ nodes b d X) : Y.Sublist X := by
  induction d generalizing Y with
  | zero => simp [nodes] at hy
  | succ d ih =>
    rw [nodes_succ,List.mem_cons] at hy
    rcases hy with rfl|hy
    · exact List.Sublist.refl _
    obtain ⟨Z,hz,hin⟩ := List.mem_flatMap.mp hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hin
    exact (child_sub Z i).trans (ih Z hz)

private def emitTree (b : ℕ) (S : List Bits) : List (List Bits) :=
  (S.filter fun X => !(min b X.length == X.length)).map fun X => X :: branches b X

private theorem emitTree_poly : ComputableInPolyTime
    (fun p : ℕ × List Bits => emitTree p.1 p.2)
    (encProd encUnary (encList encBits)) (encList (encList encBits)) := by
  let U := encProd encUnary (encList encBits)
  have b := (fst U encBits).fst'
  have x := snd U encBits
  have n := length_list' x
  have h := filterWithInput (test := fun p : ℕ × List Bits => fun Y : Bits =>
    !(min p.1 Y.length == Y.length)) (snd encUnary (encList encBits))
    (bool_not.comp (unary_beq (unary_min.comp (b.prod n)) n))
  exact mapWithInput h (cons' x (branches_poly.comp (b.prod x)))

def treeMachine (b m : ℕ) (X : Bits) := emitTree b (nodes b (2*(b+1)*m) X)

theorem unary_scale : ComputableInPolyTime scale encUnary encUnary :=
  unary_sqrt.comp (unary_div' unary_log_two
    (unary_add' (unary_log_two.comp unary_log_two) (const 1)))

/-- The branching factor and depth are both variable. The input bound
on the dimension gives an N^8 bound on the number of intermediate words. -/
theorem treeMachine_poly {α : Type} {ι : α ↪ List Bool} {N m : α → ℕ} {X : α → Bits}
    (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime m ι encUnary)
    (word : ComputableInPolyTime X ι encBits)
    (pos : ∀ x, 2 ≤ N x) (small : ∀ x, m x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => treeMachine (scale (N x)) (m x) (X x)) ι
      (encList (encList encBits)) := by
  have hn : PolyBounded (fun x => (ι x).length) N := by simpa using size.polyBounded_length
  have width := unary_scale.comp size
  have count := unary_mul' (unary_mul' (const 2) (unary_add' width (const 1))) dim
  have total := (hn.pow 8).mul (((PolyBounded.const 2).mul word.polyBounded_length).add
    (PolyBounded.const 1))
  refine emitTree_poly.comp (width.prod (iterateWith (step := expandTree) (width.prod word)
    count (const []) expand_poly total ?_))
  intro x i hi
  let b := scale (N x)
  refine (length_encList_le encBits (nodes b i (X x)) (b := (encBits (X x)).length)
    (fun Y h => length_encList_sublist encPoint (nodes_sub b i _ Y h))).trans
      (Nat.mul_le_mul_right _ ?_)
  apply le_trans ((Nat.le_succ _).trans (nodes_size (scale_pos (pos x)) i (X x)))
  apply le_trans _ (scale_poly (pos x) 2)
  apply Nat.pow_le_pow_right (Nat.succ_pos _)
  apply hi.trans
  rw [pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ ((small x).trans (Nat.le_succ _))

private theorem nodes_iff (b d : ℕ) (X Y : Bits) :
    Y ∈ nodes b (d+1) X ↔ Y = X ∨ ∃ Z ∈ branches b X, Y ∈ nodes b d Z := by
  induction d generalizing X Y with
  | zero => simp [nodes_succ, show ∀ Z, nodes b 0 Z = [] from fun _ => rfl]
  | succ d ih =>
    rw [nodes_succ,List.mem_cons,List.mem_flatMap]
    conv =>
      lhs
      simp only [ih]
    simp only [nodes_succ b d,List.mem_cons,List.mem_flatMap]
    grind

variable {m : ℕ}

private theorem ordered_sublist {α β : Type} [DecidableEq α] [LinearOrder β]
    {f : α → β} {hf : Function.Injective f} {X : Finset α} {L : List α}
    (h : L.Sublist (ordered f hf X)) : ordered f hf L.toFinset = L := by
  let _ := LinearOrder.lift' f hf
  have sorted (S : Finset α) : (ordered f hf S).Pairwise (· ≤ ·) :=
    Finset.pairwise_sort S (· ≤ ·)
  exact List.Perm.eq_of_pairwise' (sorted _) ((sorted X).sublist h)
    ((List.perm_ext_iff_of_nodup ordered_nd (h.nodup ordered_nd)).mpr (by intro a; simp))

private theorem sub_sorted {X : Word m} {L : List (Cube m)} (h : L.Sublist (bits X)) :
    wordKey L.toFinset = L.map List.ofFn :=
  congrArg (List.map List.ofFn) (ordered_sublist h)

private theorem branches_map (b : ℕ) (L : List (Cube m)) :
    branches b (L.map List.ofFn) =
      List.ofFn (fun i : Fin (b+1) => (child L i).map List.ofFn) := by
  simp [branches,child,List.map_take,List.map_drop]

private theorem emit_iff (b : ℕ) (S : List Bits) (t : List Bits) :
    t ∈ emitTree b S ↔ ∃ Y ∈ S, b < Y.length ∧ Y :: branches b Y = t := by
  simp [emitTree,and_assoc]

private theorem emit_succ (b d : ℕ) (X : Bits) (t : List Bits) :
    t ∈ emitTree b (nodes b (d+1) X) ↔ b < X.length ∧
      (X :: branches b X = t ∨ ∃ Z ∈ branches b X, t ∈ emitTree b (nodes b d Z)) := by
  constructor
  · intro ht
    obtain ⟨Y,hy,hb,rfl⟩ := (emit_iff _ _ _).mp ht
    refine ⟨hb.trans_le (nodes_sub b _ X Y hy).length_le,?_⟩
    rcases (nodes_iff _ _ _ _).mp hy with rfl|⟨Z,hz,hy⟩
    · exact .inl rfl
    exact .inr ⟨Z,hz,(emit_iff _ _ _).mpr ⟨Y,hy,hb,rfl⟩⟩
  · rintro ⟨hb,rfl|⟨Z,hz,ht⟩⟩
    · exact (emit_iff _ _ _).mpr ⟨X,(nodes_iff _ _ _ _).mpr (.inl rfl),hb,rfl⟩
    obtain ⟨Y,hy,hb,rfl⟩ := (emit_iff _ _ _).mp ht
    exact (emit_iff _ _ _).mpr ⟨Y,(nodes_iff _ _ _ _).mpr (.inr ⟨Z,hz,hy⟩),hb,rfl⟩

private theorem tree_eq_aux (b d : ℕ) (X : Word m) (L : List (Cube m))
    (h : L.Sublist (bits X)) (t : List Bits) :
    t ∈ emitTree b (nodes b d (L.map List.ofFn)) ↔ t ∈ (runDepth b d L).map testKey := by
  induction d generalizing L with
  | zero => simp [emitTree,nodes,runDepth]
  | succ d ih =>
    rw [emit_succ,List.length_map,runDepth]
    split
    · simp [Nat.not_lt.mpr ‹L.length ≤ b›]
    · have eq : testKey (test b L) = L.map List.ofFn :: branches b (L.map List.ofFn) := by
        unfold testKey test
        rw [sub_sorted h,branches_map]
        congr 1
        apply congrArg List.ofFn
        funext i
        exact sub_sorted ((child_sub _ _).trans h)
      rw [List.map_cons,List.mem_cons,eq,and_iff_right (by omega : b < L.length)]
      apply or_congr (eq_comm)
      rw [branches_map,List.map_flatMap,List.mem_flatMap]
      simp only [List.mem_ofFn,List.mem_finRange,true_and]
      constructor
      · rintro ⟨Y,⟨i,rfl⟩,ht⟩
        exact ⟨i,(ih _ ((child_sub _ _).trans h)).mp ht⟩
      · rintro ⟨i,ht⟩
        exact ⟨_,⟨i,rfl⟩,(ih _ ((child_sub _ _).trans h)).mpr ht⟩

/-- Breadth-first emission and the recursive implementation have identical
sets of test keys. Word order is inherited from the original sorted list. -/
theorem treeMachine_eq (b : ℕ) (X : Word m) :
    (treeMachine b m (wordKey X)).toFinset = ((treeRun b m (bits X)).map testKey).toFinset := by
  ext t
  rw [List.mem_toFinset,List.mem_toFinset]
  exact tree_eq_aux b _ X _ (List.Sublist.refl _) t

theorem treeMachine_tests (b : ℕ) (X : Word m) :
    (treeMachine b m (wordKey X)).toFinset = (treeTests b X).image testKey := by
  rw [treeMachine_eq]
  ext t
  simp [treeTests]

end General.Compressed
