import BlockInput
import ScalarQuery

/-! Parameters supplied in unary, with separate bounds for the two
variable powers. Variable names in the local CNF stay in binary. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure Uniform {X : Type} (ι : X ↪ List Bool) (u : X → BlockInput) : Prop where
  formula : ComputableInPolyTime (fun x => (u x).θ) ι encCNF
  b : ComputableInPolyTime (fun x => (u x).b) ι encUnary
  m : ComputableInPolyTime (fun x => (u x).m) ι encUnary
  q : ComputableInPolyTime (fun x => (u x).q) ι encUnary
  s : ComputableInPolyTime (fun x => (u x).s) ι encUnary
  w : ComputableInPolyTime (fun x => (u x).w) ι encUnary
  R : ComputableInPolyTime (fun x => (u x).R) ι encUnary
  b_pos : ∀ x, 0 < (u x).b
  q_pos : ∀ x, 0 < (u x).q
  cap : ComputableInPolyTime (fun x => (u x).b ^ (u x).m) ι encUnary
  space : ComputableInPolyTime (fun x => (u x).q ^ ((u x).m+1)) ι encUnary


namespace Uniform
variable {X : Type} {ι : X ↪ List Bool} {u : X → BlockInput} (H : Uniform ι u)
  {v j i a c z s : X → ℕ} {xs : X → Point}

include H

theorem pull {Y : Type} {κ : Y ↪ List Bool} {f : Y → X} (hf : ComputableInPolyTime f κ ι) :
    Uniform κ (fun y => u (f y)) :=
  ⟨H.formula.comp hf,H.b.comp hf,H.m.comp hf,H.q.comp hf,H.s.comp hf,H.w.comp hf,H.R.comp hf,
    fun y => H.b_pos (f y),fun y => H.q_pos (f y),H.cap.comp hf,H.space.comp hf⟩

theorem size_time : ComputableInPolyTime (fun x => (u x).size) ι encUnary :=
  unary_add' (unary_add' (const 3) H.m) H.w

theorem point (hv : ComputableInPolyTime v ι encUnary) (hi : ComputableInPolyTime i ι encUnary) :
    ComputableInPolyTime (fun x => pointArg (u x).q (u x).m (v x) (i x)) ι encUnary :=
  Residues.digit_time H.q H.q_pos (unary_add' H.m (const 1)) H.space
    (unary_div' hv (unary_mul' H.space H.space)) (unary_add' hi (const 1))

theorem location (hv : ComputableInPolyTime v ι encNat) (hi : ComputableInPolyTime i ι encUnary) :
    ComputableInPolyTime (fun x => (u x).lookup (v x) (i x)) ι encUnary := by
  have a := idxOfWithInput (vars_time.comp H.formula) hv
  exact ComputableInPolyTime.ite (unary_le' H.cap a) (const 0)
    (Residues.digit_time H.b H.b_pos H.m H.cap a hi)

theorem grid_time {f : X → ℕ → ℕ} (hv : ComputableInPolyTime v ι encUnary)
    (hf : ComputableInPolyTime (fun y : X × ℕ => f y.1 y.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun x => (u x).grid (v x) (f x)) ι encUnary := by
  have p := fst ι encUnary
  exact Residues.grid_time H.q H.q_pos H.b H.b_pos H.m H.cap hf
    ((H.pull p).point (hv.comp p) (snd _ _))

end Uniform
end General.Compressed.ClauseField.BlockInput
