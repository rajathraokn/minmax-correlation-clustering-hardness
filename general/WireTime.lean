import Wire

/-! Uniform machines for the rotated incidences of `Wire.lean`. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev encPos : Pos ↪ List Bool := encProd encUnary encUnary

namespace ViewTest

variable {X : Type} {ι : X ↪ List Bool} {m k : X → ℕ} (T : ∀ x, ViewTest (m x)) {turn : X → Turn}

theorem spread_query_poly
    (slots : ComputableInPolyTime (fun x => (T x).slots) ι encUnary)
    (degree : ComputableInPolyTime k ι encUnary)
    (rot : ComputableInPolyTime (fun z : X × Pos × ℕ => turn z.1 z.2.1 z.2.2)
      (encProd ι (encProd encPos encUnary)) (encProd encPos encUnary)) :
    ComputableInPolyTime (fun z : X × Pos => ((T z.1).spread (k z.1) (turn z.1)).query z.2.1 z.2.2)
      (encProd ι encPos) encUnary := by
  have z : ComputableInPolyTime (fun x => x) (encProd ι encPos) (encProd ι encPos) := id'
  have kk := degree.comp z.fst'
  have s := slots.comp z.fst'
  have u := z.snd'.snd'
  have v := rot.comp (z.fst'.prod ((z.snd'.fst'.prod (unary_div' u kk)).prod (unary_mod' u kk)))
  exact unary_add' (unary_mul' v.fst'.fst' s) v.fst'.snd'

theorem incoming_poly
    (slots : ComputableInPolyTime (fun x => (T x).slots) ι encUnary)
    (degree : ComputableInPolyTime k ι encUnary)
    (rot : ComputableInPolyTime (fun z : X × Pos × ℕ => turn z.1 z.2.1 z.2.2)
      (encProd ι (encProd encPos encUnary)) (encProd encPos encUnary)) :
    ComputableInPolyTime (fun z : X × Pos => (T z.1).incoming (k z.1) (turn z.1) z.2.1 z.2.2)
      (encProd ι encPos) encPos := by
  have z : ComputableInPolyTime (fun x => x) (encProd ι encPos) (encProd ι encPos) := id'
  have kk := degree.comp z.fst'
  have s := slots.comp z.fst'
  have u := z.snd'.fst'
  have v := rot.comp (z.fst'.prod (((unary_div' u s).prod (unary_mod' u s)).prod z.snd'.snd'))
  exact v.fst'.fst'.prod (unary_add' (unary_mul' v.fst'.snd' kk) v.snd')

theorem reversePort_poly
    (degree : ComputableInPolyTime k ι encUnary)
    (rot : ComputableInPolyTime (fun z : X × Pos × ℕ => turn z.1 z.2.1 z.2.2)
      (encProd ι (encProd encPos encUnary)) (encProd encPos encUnary)) :
    ComputableInPolyTime (fun z : X × Pos => reversePort (k z.1) (turn z.1) z.2)
      (encProd ι encPos) encUnary := by
  have z : ComputableInPolyTime (fun x => x) (encProd ι encPos) (encProd ι encPos) := id'
  have kk := degree.comp z.fst'
  have u := z.snd'.snd'
  exact (rot.comp (z.fst'.prod ((z.snd'.fst'.prod (unary_div' u kk)).prod
    (unary_mod' u kk)))).snd'

theorem spread_read_poly
    (degree : ComputableInPolyTime k ι encUnary)
    (read : X × ℕ × ℕ × Point → Point)
    (read_time : ComputableInPolyTime read
      (encProd ι (encProd encUnary (encProd encUnary encPoint))) encPoint) :
    ComputableInPolyTime (fun z : X × ℕ × ℕ × Point =>
        read (z.1,z.2.1,z.2.2.1 / k z.1,z.2.2.2))
      (encProd ι (encProd encUnary (encProd encUnary encPoint))) encPoint := by
  let E := encProd ι (encProd encUnary (encProd encUnary encPoint))
  have z : ComputableInPolyTime (fun x => x) E E := id'
  have kk := degree.comp z.fst'
  exact read_time.comp (z.fst'.prod (z.snd'.fst'.prod
    ((unary_div' z.snd'.snd'.fst' kk).prod z.snd'.snd'.snd')))

end ViewTest
end General.Compressed

