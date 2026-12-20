import PowerWire

/-! Enumerate the incidences at a location, apply a numbered rotation and
look up the new incidence. No inverse oracle for the original queries is needed. -/
namespace General.Compressed.ViewTest
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {m : X → ℕ} (T : ∀ x, ViewTest (m x))
    (tapes : ComputableInPolyTime (fun x => (T x).tapes) ι encUnary)
    (slots : ComputableInPolyTime (fun x => (T x).slots) ι encUnary)
    (query : ComputableInPolyTime (fun z : X × Pos => (T z.1).atPos z.2)
      (encProd ι encPos) encUnary)
include tapes slots query

theorem occurrences_poly :
    ComputableInPolyTime (fun z : X × Pos => (T z.1).occurrences ((T z.1).atPos z.2))
      (encProd ι encPos) (encList encPos) := by
  let E := encProd ι encPos
  have allPairs : ComputableInPolyTime (fun z : X × Pos =>
      (List.range (T z.1).tapes).product (List.range (T z.1).slots)) E (encList encPos) := by
    have a := fst E encUnary
    have b := fst (encProd E encUnary) encUnary
    exact flatMapWithInput (unary_range' (tapes.comp (fst ι encPos)))
      (mapWithInput (unary_range' (slots.comp a.fst')) (b.snd'.prod (snd _ _)))
  have u := fst E encPos
  exact filterWithInput (test := fun (z : X × Pos) (p : Pos) => (T z.1).atPos p == (T z.1).atPos z.2)
    allPairs (unary_beq (query.comp (u.fst'.prod (snd _ _))) (query.comp u))

theorem rotate_poly {step : X → Step}
    (rot : ComputableInPolyTime (fun z : X × (ℕ × ℕ × ℕ) => step z.1 z.2)
      (encProd ι encStep) encPos) :
    ComputableInPolyTime (fun z : X × Pos × ℕ => (T z.1).rotate (step z.1) z.2.1 z.2.2)
      (encProd ι (encProd encPos encUnary)) (encProd encPos encUnary) := by
  let E := encProd ι (encProd encPos encUnary)
  have z : ComputableInPolyTime (fun x => x) E E := id'
  have l := (occurrences_poly T tapes slots query).comp (z.fst'.prod z.snd'.fst')
  have a := rot.comp (z.fst'.prod ((length_list' l).prod
    ((idxOfWithInput l z.snd'.fst').prod z.snd'.snd')))
  exact (listGetDWithInput l a.fst' (0,0)).prod a.snd'

end General.Compressed.ViewTest
