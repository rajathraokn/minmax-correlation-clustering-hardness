import PowerWire
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family

/-! The arithmetic expander family as a numbered base step. Ports are
numbered through a fixed equivalence of the constant label type with
`Fin baseDegree`; out-of-range ports are reduced modulo the degree. -/
namespace General.Compressed

open Cslib Cslib.RotationMap Turing.MultiTapeTM

private abbrev BaseLabel := AffinePlaneFamilyLabel (ZMod 257) 257

noncomputable def baseDegree : ℕ := Fintype.card BaseLabel

theorem base_pos : 0 < baseDegree := Fintype.card_pos

private noncomputable def labelEquiv : BaseLabel ≃ Fin baseDegree := Fintype.equivFin _

private noncomputable def decodePort (d : ℕ) : BaseLabel :=
  labelEquiv.symm ⟨d % baseDegree, Nat.mod_lt _ base_pos⟩

private noncomputable def encodePort (l : BaseLabel) : ℕ := (labelEquiv l).val

noncomputable def baseStep : Step := fun z =>
  let r := arithmeticExpanderRotate (z.1, z.2.1, decodePort z.2.2)
  (r.1, encodePort r.2)

noncomputable def baseExpansion : ℝ := 1 - 3 / (10 * (257 : ℝ)^8)

theorem expansion_nonneg : 0 ≤ baseExpansion := by
  unfold baseExpansion
  norm_num

theorem expansion_lt_one : baseExpansion < 1 := by
  unfold baseExpansion
  norm_num

theorem base_numbered : Numbered baseDegree baseStep baseExpansion := by
  intro n
  refine ⟨(arithmeticExpander n).relabel labelEquiv, ?_, ?_⟩
  · rw [spectralExpansion_relabel]
    exact spectralExpansion_arithmeticExpander_le n
  · intro z d
    have hd : decodePort d.val = labelEquiv.symm d := by
      unfold decodePort
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt d.isLt)
    simp only [baseStep, hd, arithmeticExpanderRotate_eq]
    rfl

theorem baseStep_poly : ComputableInPolyTime baseStep encStep encPos := by
  have hn := ComputableInPolyTime.fst encUnary encPos
  have hrest := ComputableInPolyTime.snd encUnary encPos
  have hv := hrest.fst'
  have hd := hrest.snd'
  have hlabel := (ComputableInPolyTime.of_finite (encIn := encFinite (Fin baseDegree))
    (encOut := encFinite BaseLabel) labelEquiv.symm).comp
    ((ComputableInPolyTime.unary_finMod base_pos (encFinite (Fin baseDegree))).comp hd)
  have hrot := (polytime_arithmeticExpanderRotate (encFinite BaseLabel)).comp
    (hn.prod (hv.prod hlabel))
  exact hrot.fst'.prod ((ComputableInPolyTime.of_finite (encIn := encFinite BaseLabel)
    (encOut := encUnary) encodePort).comp hrot.snd')

end General.Compressed

