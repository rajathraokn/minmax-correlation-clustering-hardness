import Runtime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup

/-! Resolve variable-length bit words to positions. The machine is shared
by all dimensions and all fanouts. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Token := Bool × List (List Bool)
abbrev Ref := ℕ × Token
abbrev Packet := ℕ × List Token × List (Ref × Bool) × List (Ref × Ref) × List (Ref × List Ref)

abbrev encToken := encProd encBool (encList (encList encBool))
abbrev encRef := encProd encUnary encToken
abbrev encPacket := encProd encUnary (encProd (encList encToken)
  (encProd (encList (encProd encRef encBool))
    (encProd (encList (encProd encRef encRef))
      (encList (encProd encRef (encList encRef))))))
abbrev encResolved := encProd encUnary (encProd encE (encList (encProd encK (encList encK))))

def locate (L : List Token) (a : Ref) : Key := (a.1,@List.idxOf Token instBEqOfDecidableEq a.2 L)

def resolve (p : Packet) : ℕ × Eqns × List (Key × List Key) :=
  let loc := locate p.2.1
  (p.1, p.2.2.1.map (fun x => (key (loc x.1),Sum.inl x.2)) ++
    p.2.2.2.1.map (fun x => (key (loc x.1),key (loc x.2))),
    p.2.2.2.2.map (fun x => (loc x.1,x.2.map loc)))

private theorem loc_poly {X : Type} {enc : X ↪ List Bool} {L : X → List Token} {a : X → Ref}
    (l : ComputableInPolyTime L enc (encList encToken))
    (r : ComputableInPolyTime a enc encRef) :
    ComputableInPolyTime (fun x => locate (L x) (a x)) enc encK :=
  r.fst'.prod (idxOfWithInput l r.snd')

private theorem hub_poly {X : Type} {enc : X ↪ List Bool} {x : X → Key}
    (h : ComputableInPolyTime x enc encK) :
    ComputableInPolyTime (fun a => key (x a)) enc encH :=
  (sumInr _ _).comp ((sumInr _ _).comp h)

theorem resolve_poly : ComputableInPolyTime resolve encPacket encResolved := by
  have p : ComputableInPolyTime (fun p : Packet => p) encPacket encPacket := id'
  unfold resolve
  refine p.fst'.prod ((listAppend' (mapWithInput p.snd'.snd'.fst' ?_)
    (mapWithInput p.snd'.snd'.snd'.fst' ?_)).prod
      (mapWithInput p.snd'.snd'.snd'.snd' ?_))
  · have x := snd encPacket (encProd encRef encBool)
    have l := (fst encPacket (encProd encRef encBool)).snd'.fst'
    exact (hub_poly (loc_poly l x.fst')).prod ((sumInl _ _).comp x.snd')
  · have x := snd encPacket (encProd encRef encRef)
    have l := (fst encPacket (encProd encRef encRef)).snd'.fst'
    exact (hub_poly (loc_poly l x.fst')).prod (hub_poly (loc_poly l x.snd'))
  · have x := snd encPacket (encProd encRef (encList encRef))
    have l := (fst encPacket (encProd encRef (encList encRef))).snd'.fst'
    exact (loc_poly l x.fst').prod (mapWithInput (f := fun z => locate z.1.2.1)
      x.snd' (loc_poly (l.comp (fst _ _)) (snd _ _)))

end General.Compressed
