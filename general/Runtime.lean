import Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Pi

namespace General
open Turing.MultiTapeTM

abbrev encK := encProd encUnary encUnary
abbrev encH := encSum encBool (encSum encUnary encK)
abbrev encN := encSum encH (encProd (encList encK) (encProd encUnary encK))
abbrev encV := encSum encN (encProd encN (encProd encN encUnary))
abbrev encG := encList (encProd encV (encProd encV encBool))
abbrev encE := encList (encProd encH encH)
noncomputable abbrev encT (R : ℕ) := encProd encK (encPi (Index := Fin (R+1)) encK)

open ComputableInPolyTime

private theorem wire_poly {X : Type} {enc : X ↪ List Bool} (R : ℕ)
    {a b : X → Node} (ha : ComputableInPolyTime a enc encN)
    (hb : ComputableInPolyTime b enc encN) :
    ComputableInPolyTime (fun x => wire R (a x) (b x)) enc encG := by
  unfold wire
  refine flatMapConst _ ?_
  intro i _
  have hx : ComputableInPolyTime (fun x => aux (a x) (b x) i) enc encV :=
    (sumInr _ _).comp (ha.prod (hb.prod (const i)))
  exact cons' (((sumInl _ _).comp ha).prod (hx.prod (const true)))
    (cons' (((sumInl _ _).comp hb).prod (hx.prod (const true))) (const []))

private theorem emit_poly (R : ℕ) :
    ComputableInPolyTime (emit (R := R)) (encT R) encG := by
  have head : ComputableInPolyTime (fun t : Test R => t.1) (encT R) encK := fst _ _
  have query (i : Fin (R+1)) :
      ComputableInPolyTime (fun t : Test R => t.2 i) (encT R) encK :=
    (pi_apply encK i).comp (snd _ _)
  have hc : ComputableInPolyTime (code (R := R)) (encT R) (encList encK) :=
    cons' head (ofFn (values := fun t : Test R => t.2) query)
  have hc' : ComputableInPolyTime (center (R := R)) (encT R) encN :=
    (sumInr _ _).comp (hc.prod ((const 0).prod head))
  have hk : ComputableInPolyTime (fun x => hub (key x)) encK encN :=
    (sumInl _ _).comp ((sumInr _ _).comp (sumInr _ _))
  unfold emit
  refine listAppend' (wire_poly R hc' (hk.comp head)) (flatMapConst _ ?_)
  intro i _
  have hl : ComputableInPolyTime (fun t : Test R => leaf t i) (encT R) encN :=
    (sumInr _ _).comp (hc.prod ((const (i.val + 1)).prod (query i)))
  exact cons' (((sumInl _ _).comp hc').prod (((sumInl _ _).comp hl).prod (const true)))
    (wire_poly R hl (hk.comp (query i)))

/-- For each fixed R the graph compiler is polynomial-time on the
encoded list of equalities and the list of star tests. -/
theorem compile_poly (R : ℕ) :
    ComputableInPolyTime (fun z : Eqns × List (Test R) => compile R z.1 z.2)
      (encProd encE (encList (encT R))) encG := by
  have hw : ComputableInPolyTime (fun e : Hub × Hub => wire R (hub e.1) (hub e.2))
      (encProd encH encH) encG :=
    wire_poly R ((sumInl _ _).comp (fst _ _)) ((sumInl _ _).comp (snd _ _))
  unfold compile
  exact listAppend' (listAppend' (const (frame R))
    (flatMapWithInput (fst _ _) (hw.comp (snd _ _))))
    (flatMapWithInput (snd _ _) ((emit_poly R).comp (snd _ _)))

end General
