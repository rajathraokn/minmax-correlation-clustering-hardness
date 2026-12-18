import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Astra.Ordered

namespace Astra.Frontier
open Turing.MultiTapeTM Astra.Ordered

abbrev encFamily := encList (encList encNat)
abbrev encMatrix := encList (encList encBool)
abbrev encCode := encProd encNat (encList encNat)

theorem codes_poly :
    ComputableInPolyTime (fun p : Family × Nat => codes p.1 p.2)
      (encProd encFamily encNat) (encList encCode) := by
  have inc : ComputableInPolyTime (fun p : Family × Nat => incident p.1 p.2)
      (encProd encFamily encNat) encFamily := by
    unfold incident
    exact ComputableInPolyTime.filterWithInput
      (test := fun (p : Family × Nat) (s : List Nat) => decide (p.2 ∈ s))
      (ComputableInPolyTime.fst encFamily encNat) (by fun_prop)
  have pins : ComputableInPolyTime
      (fun p : Family × Nat => (incident p.1 p.2).map (fun s => (p.2,s)))
      (encProd encFamily encNat) (encList encCode) :=
    ComputableInPolyTime.mapWithInput (f := fun p s => (p.2,s)) inc (by fun_prop)
  have hub : ComputableInPolyTime (fun p : Family × Nat => ((p.2,[]) : Code))
      (encProd encFamily encNat) encCode := by fun_prop
  exact hub.cons' (hub.cons' pins)

theorem entry_poly : ComputableInPolyTime (fun p : Code × Code => entry p.1 p.2)
    (encProd encCode encCode) encBool := by
  unfold entry
  fun_prop

theorem reduce_poly : ComputableInPolyTime Ordered.reduce encFamily encMatrix := by
  have nums : ComputableInPolyTime (fun C : Family => List.range C.length)
      encFamily (encList encNat) := by
    have size : ComputableInPolyTime (fun C : Family => C.length) encFamily encUnary :=
      ComputableInPolyTime.length_list (encList encNat)
    simpa [Function.comp_def] using
      (ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
        (ComputableInPolyTime.range.comp size)
  have vs : ComputableInPolyTime (fun C : Family => (List.range C.length).flatMap (codes C))
      encFamily (encList encCode) :=
    ComputableInPolyTime.flatMapWithInput (f := codes)
      nums codes_poly
  have row : ComputableInPolyTime (fun p : List Code × Code => p.1.map (entry p.2))
      (encProd (encList encCode) encCode) (encList encBool) :=
    ComputableInPolyTime.mapWithInput (f := fun (p : List Code × Code) y => entry p.2 y)
      (ComputableInPolyTime.fst (encList encCode) encCode)
      (entry_poly.comp (g := fun z : (List Code × Code) × Code => (z.1.2,z.2)) (by fun_prop))
  have square : ComputableInPolyTime (fun l : List Code => l.map fun x => l.map (entry x))
      (encList encCode) encMatrix :=
    ComputableInPolyTime.mapWithInput (f := fun (l : List Code) x => l.map (entry x))
      (ComputableInPolyTime.id') row
  exact square.comp vs

end Astra.Frontier
