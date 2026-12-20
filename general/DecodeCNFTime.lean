import DecodeCNF

namespace General.Compressed.NandCode
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

theorem indexed (n : ℕ) (gs : List Pos) (i : ℕ) :
    constraints (n+i) gs = (gs.zipIdx i).flatMap (fun x => gateCNF (n+x.2) x.1) := by
  induction gs generalizing i with
  | nil => simp [constraints]
  | cons g gs ih =>
    rw [constraints,List.zipIdx_cons,List.flatMap_cons, Nat.add_assoc,ih]

theorem gate_time {X : Type} {ι : X ↪ List Bool} {z : X → ℕ} {g : X → Pos}
    (hz : ComputableInPolyTime z ι encUnary) (hg : ComputableInPolyTime g ι encPos) :
    ComputableInPolyTime (fun x => gateCNF (z x) (g x)) ι encCNF := by
  have v := unary_to_binary.comp hz
  have a := unary_to_binary.comp hg.fst'
  have b := unary_to_binary.comp hg.snd'
  exact cons' (cons' (v.prod (const true)) (cons' (a.prod (const true)) (const [])))
    (cons' (cons' (v.prod (const true)) (cons' (b.prod (const true)) (const [])))
      (cons' (cons' (v.prod (const false)) (cons' (a.prod (const false))
        (cons' (b.prod (const false)) (const [])))) (const [])))

theorem formula_time : ComputableInPolyTime formula encNand encCNF := by
  have x : ComputableInPolyTime (fun c => c) encNand encNand := id'
  have gate := snd encNand (encProd encPos encUnary)
  have size := x.fst'.comp (fst encNand (encProd encPos encUnary))
  have constraintsTime : ComputableInPolyTime (fun c : NandCode => constraints c.1 c.2.2)
      encNand encCNF := by
    have eq (c : NandCode) := indexed c.1 c.2.2 0
    simp only [Nat.add_zero] at eq
    simp_rw [eq]
    exact flatMapWithInput (f := fun c v => gateCNF (c.1+v.2) v.1)
      ((zipIdx encPos).comp x.snd'.snd') (gate_time (unary_add' size gate.snd') gate.fst')
  have j := unary_to_binary.comp (snd encNand encUnary)
  have inputs := mapWithInput (encB := encList (encProd encNat encBool)) (f := fun _ : NandCode => mention) (unary_range' x.fst')
    (cons' (j.prod (const true)) (cons' (j.prod (const false)) (const [])))
  exact cons' (cons' ((unary_to_binary.comp x.snd'.fst').prod (const true)) (const []))
    (listAppend' inputs constraintsTime)

end General.Compressed.NandCode
