import StageBound
import LiftRun
import ShiftRun

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β γ : Type} {m b : ℕ}

def across (lift : Point → α → α) (pts : Bits) (xs : List α) :=
  pts.flatMap fun p => xs.map (lift p)

private theorem across_poly {lift : Point → α → α} {e : α ↪ List Bool}
    (h : ComputableInPolyTime (fun x : Point × α => lift x.1 x.2)
      (encProd encPoint e) e) :
    ComputableInPolyTime (fun x : Bits × List α => across lift x.1 x.2)
      (encProd encBits (encList e)) (encList e) := by
  let U := encProd encBits (encList e)
  let V := encProd U encPoint
  exact flatMapWithInput (fst _ _) (mapWithInput (fst U encPoint).snd'
    (h.comp ((fst V e).snd'.prod (snd V e))))

private theorem across_mem [DecidableEq γ] {f : β → α} {g : γ → α} {S : Finset β}
    {xs : List α} {lift : Point → α → α} {F : Cube m → β → γ}
    (mem : ∀ a, a ∈ xs ↔ ∃ z ∈ S, f z = a)
    (step : ∀ t z, lift (List.ofFn t) (f z) = g (F t z)) (a : α) :
    a ∈ across lift (tuples [false,true] m) xs ↔
      ∃ z ∈ Finset.univ.biUnion (fun t => S.image (F t)), g z = a := by
  have pts (p : Point) : p ∈ tuples [false,true] m ↔ ∃ t : Cube m, List.ofFn t = p := by
    rw [← mem_canon,cube_canon]
    simp [wordKey,bits]
  simp only [across,List.mem_flatMap,pts,List.mem_map,mem,Finset.mem_biUnion,
    Finset.mem_univ,true_and,Finset.mem_image]
  constructor
  · rintro ⟨_,⟨t,rfl⟩,_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨t,z,hz,rfl⟩,(step t z).symm⟩
  · rintro ⟨_,⟨t,z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨t,rfl⟩,_,⟨z,hz,rfl⟩,step t z⟩

def advance (s : Families) (l : Layer) : Families :=
  (canon (across liftWord l.1 s.1),
   canon (shiftKeys l.2.1 l.2.2 ++ across liftKey l.1 s.2))

theorem advance_poly : ComputableInPolyTime (fun p : Families × Layer => advance p.1 p.2)
    (encProd encFamilies encLayer) encFamilies := by
  have s := fst encFamilies encLayer
  have l := snd encFamilies encLayer
  exact (canon_poly point_compare.rows ((across_poly liftWord_poly).comp
    (l.fst'.prod s.fst'))).prod (canon_poly point_compare.rows.rows
      (listAppend' (shiftKeys_poly.comp l.snd') ((across_poly liftKey_poly).comp
        (l.fst'.prod s.snd'))))

theorem advance_eq (big : cutoff b < 2^m) :
    advance (stage b m) (layer b m) = stage b (m+1) := by
  have words (a : Bits) : a ∈ keysOf (targets b m) ↔
      ∃ Y ∈ targets b m, wordKey Y = a := by simp [keysOf]
  have tests (k : List Bits) : k ∈ (testList (probes b m)).map testKey ↔
      ∃ z ∈ probes b m, testKey z = k := by simp
  simp only [advance,stage,layer,targets,probes,big,↓reduceIte]
  apply Prod.ext
  · exact canon_eq (hf := word_inj)
      (across_mem (F := fun t => pull (fold t)) words liftWord_eq)
  · apply canon_eq (hf := test_inj)
    intro k
    rw [List.mem_append,shiftKeys_mem,across_mem (F := liftTest) tests liftKey_eq]
    simp only [nextTests,Finset.mem_union,or_and_right,exists_or]

end General.Compressed
