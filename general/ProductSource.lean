import ProductGame
import Canon

/-! A uniform machine for fixed-round repetition with variable alphabet
width. One unary endpoint pair and one table per input edge suffice. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

variable {α β X : Type} {A C d j m : ℕ}

private def readImage (t : Table) (x : Point) :=
  ((t.find? (fun p => x == p.1)).getD ([],[])).2

private theorem readImage_poly : ComputableInPolyTime (fun x : Table × Point =>
    readImage x.1 x.2) (encProd encTable encPoint) encPoint := by
  let U := encProd encTable encPoint
  let V := encProd encPoint encPoint
  have found := findWithInput (test := fun x : Table × Point => fun p => x.2 == p.1)
    (fst encTable encPoint) (beq (fst U V).snd' (snd U V).fst')
  exact (optionGetDWithInput found (const ([],[]))).snd'

private theorem readImage_eq (e : Link m) (x : Cube m) :
    readImage (arcData e).2.2 (List.ofFn x) = List.ofFn (e.constraint x) := by
  have mem : x ∈ bits (Finset.univ : Word m) := by simp [bits]
  unfold readImage arcData
  generalize bits (Finset.univ : Word m) = L at *
  induction L with
  | nil => simp at mem
  | cons y ys ih =>
    by_cases h : x = y
    · subst y; simp
    · have h' := List.ofFn_injective.ne h
      simpa [List.find?_cons,h'] using ih ((List.mem_cons.mp mem).resolve_left h)

private abbrev encBlock := encProd encUnary (encProd (encList encTable) encPoint)

private def project : ℕ → ℕ → List Table → Point → Point
  | 0, _, _, _ => []
  | j+1, n, ts, w => readImage (ts.getD 0 []) (w.take n) ++ project j n (ts.drop 1) (w.drop n)

private theorem project_poly (j : ℕ) :
    ComputableInPolyTime (fun x => project j x.1 x.2.1 x.2.2) encBlock encPoint := by
  induction j with
  | zero => exact const []
  | succ j ih =>
    have x : ComputableInPolyTime (fun p => p) encBlock encBlock := id'
    exact listAppend' (readImage_poly.comp
      ((listGetDWithInput x.snd'.fst' (const 0) []).prod
        ((takeUnary encBool).comp (x.snd'.snd'.prod x.fst'))))
      (ih.comp (x.fst'.prod ((listDropWithInput x.snd'.fst' (const 1)).prod
        (listDropWithInput x.snd'.snd' x.fst'))))

private theorem project_eq (es : Fin j → Link m) (w : Fin j → Cube m) :
    project j m (List.ofFn fun i => (arcData (es i)).2.2) (List.ofFn (joinBits w)) =
      List.ofFn (joinBits fun i => (es i).constraint (w i)) := by
  rw [ofFn_blocks,ofFn_blocks,split_join,split_join]
  induction j with
  | zero => simp [project]
  | succ j ih =>
    simp only [List.ofFn_succ,List.flatten_cons,project,List.getD_cons_zero,List.drop_succ_cons,
      List.drop_zero]
    have h := List.length_ofFn (f := w 0)
    rw [List.take_left' h,List.drop_left' h,readImage_eq]
    exact congrArg (List.append _) (ih (fun i => es i.succ) (fun i => w i.succ))

private abbrev Batch := ℕ × ℕ × List Table
private abbrev encBatch := encProd encUnary (encProd encUnary (encList encTable))

private def attach (e : ArcData) (p : Batch) : Batch :=
  (Nat.pair e.1 p.1, Nat.pair e.2.1 p.2.1, e.2.2 :: p.2.2)

private def batches : ℕ → List ArcData → List Batch
  | 0, _ => [(0,0,[])]
  | j+1, E => E.flatMap fun e => (batches j E).map (attach e)

private theorem batches_poly (j : ℕ) :
    ComputableInPolyTime (batches j) (encList encArcData) (encList encBatch) := by
  induction j with
  | zero => exact const _
  | succ j ih =>
    let U := encList encArcData
    let V := encProd U encArcData
    have e := (fst V encBatch).snd'
    have p := snd V encBatch
    rw [show batches (j+1) = fun E => E.flatMap fun a => (batches j E).map (attach a)
      from funext fun _ => rfl]
    refine flatMapWithInput id' (mapWithInput (ih.comp (fst U encArcData)) ?_)
    exact (unary_pair.comp (e.fst'.prod p.fst')).prod
      ((unary_pair.comp (e.snd'.fst'.prod p.snd'.fst')).prod (cons' e.snd'.snd' p.snd'.snd'))

private def asBatch (L : Code α m) (R : Code β m) (v : Fin j → Cslib.PCP.Encoded.Edge (α → β)) : Batch :=
  (LabelCoverRepetition.tupleCode j (fun i => (v i).src),
   LabelCoverRepetition.tupleCode j (fun i => (v i).dst),
   List.ofFn fun i => (arcData ⟨(v i).src,(v i).dst,R.put ∘ (v i).constraint ∘ L.get⟩).2.2)

private theorem batches_eq (L : Code α m) (R : Code β m) (G : Graph (α → β)) (j : ℕ) :
    batches j ((padGame L R G).edges.map arcData) =
      (LabelCoverRepetition.tuples j G.edges).map (asBatch L R) := by
  induction j with
  | zero => simp [batches,LabelCoverRepetition.tuples,asBatch,LabelCoverRepetition.tupleCode]
  | succ j ih =>
    rw [batches,ih]
    have tail (u : Fin (j+1) → ℕ) : Fin.tail u = fun i => u i.succ := rfl
    simp only [LabelCoverRepetition.tuples,padGame,List.flatMap_map,List.map_flatMap,
      List.map_map,Function.comp_def,asBatch,LabelCoverRepetition.tupleCode,List.ofFn_succ,
      Fin.cons_zero,Fin.cons_succ,tail,attach,arcData]

abbrev encProductInput := encProd encUnary (encProd (encList encArcData) (encList encPoint))

def productArcs (j : ℕ) (x : ℕ × List ArcData × List Point) : List ArcData :=
  (batches j x.2.1).map fun b =>
    (b.1,b.2.1,x.2.2.map fun w => (w,project j x.1 b.2.2 w))

theorem productArcs_poly (j : ℕ) : ComputableInPolyTime (productArcs j)
    encProductInput (encList encArcData) := by
  let U := encProductInput
  let V := encProd U encBatch
  have x : ComputableInPolyTime (fun z => z) U U := id'
  have p := snd U encBatch
  have b := fst V encPoint
  have w := snd V encPoint
  unfold productArcs
  refine mapWithInput ((batches_poly j).comp x.snd'.fst') ?_
  refine p.fst'.prod (p.snd'.fst'.prod (mapWithInput (fst U encBatch).snd'.snd' ?_))
  exact w.prod ((project_poly j).comp (b.fst'.fst'.prod (b.snd'.snd'.snd'.prod w)))

theorem productArcs_eq (L : Code α m) (R : Code β m) (G : Graph (α → β)) (j : ℕ) :
    productArcs j (m,(padGame L R G).edges.map arcData,
      wordKey (Finset.univ : Word (j*m))) =
    (padGame (L.blocks j) (R.blocks j) (LabelCoverRepetition.pow j G)).edges.map arcData := by
  unfold productArcs
  rw [batches_eq]
  simp only [padGame,LabelCoverRepetition.edges_pow,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro v _
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [wordKey,arcData,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro w _
  refine Prod.ext rfl ?_
  let es : Fin j → Link m := fun i =>
    ⟨(v i).src,(v i).dst,R.put ∘ (v i).constraint ∘ L.get⟩
  have eq := project_eq es (splitBits w)
  rw [join_split] at eq
  exact eq

/-- Only the padded single-copy tables, N and m are needed. Both
alphabets and the number of bits may vary freely with the formula. -/
theorem BaseGames.product_poly (S : BaseGames A C d) (sound : S.SmallValue)
    (size : ComputableInPolyTime S.N encCNF encUnary)
    (dim : ComputableInPolyTime S.dim encCNF encUnary)
    (arcs : ComputableInPolyTime (fun φ =>
      (padGame (S.L φ) (S.R φ) (S.game φ)).edges.map arcData) encCNF (encList encArcData)) :
    ComputableInPolyTime (fun φ =>
      ((S.repeat sound).source.game φ).edges.map arcData) encCNF (encList encArcData) := by
  let P := (S.repeat sound).source
  have width : ComputableInPolyTime P.dim encCNF encUnary :=
    unary_mul' (const (sourceRounds C)) dim
  have bits := canon_poly point_compare (cube_poly width size P.pos P.dim_le)
  have heq (φ : CNF ℕ) : (P.game φ).edges.map arcData =
      productArcs (sourceRounds C) (S.dim φ,(padGame (S.L φ) (S.R φ) (S.game φ)).edges.map arcData,
        canon (tuples [false,true] (P.dim φ))) := by
    rw [cube_canon]
    exact (productArcs_eq (S.L φ) (S.R φ) (S.game φ) _).symm
  change ComputableInPolyTime (fun φ => (P.game φ).edges.map arcData) _ _
  simp_rw [heq]
  exact (productArcs_poly _).comp (dim.prod (arcs.prod bits))

end General.Compressed
