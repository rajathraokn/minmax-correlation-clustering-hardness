import LegalRun
import DirectRun

/-! Uniform generation of the local tests at a first-bit pairing level. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m b : ℕ}

private def mateBits (t x : Point) : Point :=
  (!(x.getD 0 false)) :: ((x.drop 1).zip t).map fun p => p.1 ^^ p.2

private theorem mateBits_poly : ComputableInPolyTime (fun z => mateBits z.1 z.2)
    (encProd encPoint encPoint) encPoint := by
  let U := encProd encPoint encPoint
  have x := snd encPoint encPoint
  have both := (zip encBool encBool).comp
    ((listDropWithInput x (const 1)).prod (fst encPoint encPoint))
  exact cons' (bool_not.comp (listGetDWithInput x (const 0) false))
    (mapWithInput both (bool_xor.comp (snd U (encProd encBool encBool))))

private theorem xor_bits (x t : Cube m) :
    ((List.ofFn x).zip (List.ofFn t)).map (fun p => p.1 ^^ p.2) =
      List.ofFn (fun i => x i ^^ t i) := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.ofFn_succ,ih]

private theorem mateBits_eq (t : Cube m) (x : Cube (m+1)) :
    mateBits (List.ofFn t) (List.ofFn x) = List.ofFn (mate t x) := by
  simp [mateBits,List.ofFn_succ,xor_bits,mate]

private def shiftLeaf (s : Bits) (t : Point) : Bits :=
  canon (s ++ s.map (mateBits t))

private theorem shiftLeaf_poly : ComputableInPolyTime (fun z => shiftLeaf z.1 z.2)
    (encProd encBits encPoint) encBits := by
  let U := encProd encBits encPoint
  have s := fst encBits encPoint
  exact canon_poly point_compare (listAppend' s
    (mapWithInput s (mateBits_poly.comp ((fst U encPoint).snd'.prod (snd U encPoint)))))

private theorem shiftLeaf_eq (S : Word (m+1)) (t : Cube m) :
    shiftLeaf (wordKey S) (List.ofFn t) = wordKey (S ∪ moved S t) := by
  apply canon_eq
  intro u
  simp only [wordKey,bits,List.mem_append,List.mem_map,ordered_mem,moved,Finset.mem_union,
    Finset.mem_image]
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨_,⟨x,hx,rfl⟩,rfl⟩)
    · exact ⟨x,.inl hx,rfl⟩
    · exact ⟨mate t x,.inr ⟨x,hx,rfl⟩,(mateBits_eq t x).symm⟩
  · rintro ⟨x,hx,rfl⟩
    rcases hx with h|⟨y,h,rfl⟩
    · exact .inl ⟨x,h,rfl⟩
    · exact .inr ⟨_,⟨y,h,rfl⟩,mateBits_eq t y⟩

private def shiftPattern (s ts : Bits) : Pattern := (s,ts.map (shiftLeaf s))

private theorem shiftPattern_eq (S : Word (m+1)) (f : Fin (b+1) → Cube m) :
    shiftPattern (wordKey S) (List.ofFn (List.ofFn ∘ f)) = patternOf (shiftTest S f) := by
  simp only [shiftPattern,List.map_ofFn,Function.comp_def,shiftLeaf_eq,patternOf,shiftTest]

def shiftKeys (centers choices : List Bits) : List (List Bits) :=
  legalKeys (centers.flatMap fun s => choices.map (shiftPattern s))

theorem shiftKeys_poly : ComputableInPolyTime (fun x => shiftKeys x.1 x.2)
    (encProd (encList encBits) (encList encBits)) (encList (encList encBits)) := by
  let U := encProd (encList encBits) (encList encBits)
  let V := encProd U encBits
  let W := encProd V encBits
  have s := (fst V encBits).snd'
  have ts := snd V encBits
  refine legalKeys_poly.comp (flatMapWithInput (fst _ _)
    (mapWithInput (fst U encBits).snd' ?_))
  exact s.prod (mapWithInput ts (shiftLeaf_poly.comp
    ((s.comp (fst W encPoint)).prod (snd W encPoint))))

theorem shiftKeys_mem (m b : ℕ) (k : List Bits) :
    k ∈ shiftKeys (slotRows (m+1) b) (tuples (tuples [false,true] m) (b+1)) ↔
      ∃ z ∈ shifts m b, testKey z = k := by
  have mem (p : Point) : p ∈ tuples [false,true] m ↔
      ∃ x : Cube m, True ∧ List.ofFn x = p := by
    rw [← mem_canon,cube_canon]
    simp [wordKey,bits]
  have ok (S : Word (m+1)) (f : Fin (b+1) → Cube m) :
      testAdditions (patternOf (shiftTest S f)) = true ↔ Legal (shiftTest S f) :=
    testAdditions_iff _ (fun _ => Finset.subset_union_left)
  simp only [shiftKeys,legalKeys,List.mem_map,List.mem_filter,List.mem_flatMap,
    slotRows_mem,tuples_image mem,shifts,Finset.mem_biUnion,Finset.mem_filter,
    Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨⟨_,⟨S,hS,rfl⟩,_,⟨f,_,rfl⟩,rfl⟩,h⟩,rfl⟩
    rw [shiftPattern_eq] at h ⊢
    exact ⟨_,⟨S,hS,⟨f,rfl⟩,(ok S f).mp h⟩,rfl⟩
  · rintro ⟨_,⟨S,hS,⟨f,rfl⟩,h⟩,rfl⟩
    exact ⟨_,⟨⟨_,⟨S,hS,rfl⟩,_,⟨f,fun _ => trivial,rfl⟩,shiftPattern_eq S f⟩,
      (ok S f).mpr h⟩,rfl⟩

end General.Compressed
