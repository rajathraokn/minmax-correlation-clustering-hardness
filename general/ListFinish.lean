import OuterTest
import ListRate

/-! The last step for an arbitrary uniform outer test with error at most
`1/r^(D+2)` and decoder lists of size at most `r^D`, where `r = stageRate A C 0`. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace OuterTest
noncomputable section

variable {A C D : ℕ} {m L : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ} (V : OuterTest m δ)
    (I : ∀ φ, Inner (m φ) (bitBudget A C φ))

/-- Generalizes `StageOuter.finish`: the outer test has width `m`, soundness
error `δ ≤ 1/r^(D+2)`, and the decoder lists have size `L ≤ r^D`. -/
def finishList (ha : 16^C ≤ A) (hc : 2*((D+3)*degreeExponent)+2 ≤ C)
    (outer : ∀ φ, δ φ ≤ 1 / (listRate A C D φ : ℝ))
    (bound : ∀ φ, L φ ≤ (stageRate A C 0 φ)^D)
    (M : InnerMachine I) (pos : ∀ φ, 0 < (I φ).coins ∧ 0 < (I φ).reads)
    (size : ∀ φ, (I φ).symbol ≤ stageRate A C 0 φ ^ (C/2) ∧
                  (I φ).width ≤ stageRate A C 0 φ ^ (C/2))
    (short : ∀ φ z r x a, (I φ).decode z r x = some a →
      Short (I φ).symbol a ∧ Short (I φ).width x)
    (enc : ∀ φ, φ ∈ ThreeSAT →
      ((V.wiring A C D).install I φ).Encodes ((V.wiring A C D).test φ) (V.accept φ))
    (list : ∀ φ, φ ∉ ThreeSAT → ((V.wiring A C D).install I φ).RowSound
      ((V.wiring A C D).test φ) (V.accept φ) (L φ) (1 / (4*(stageRate A C 0 φ : ℝ)))) :
    LocalVerifier A C := by
  let R := (V.wiring A C D).compose I M V.dim V.tapes V.slots V.positive pos
    (fun φ => list_final_fit φ ha hc (size φ).1 (size φ).2) short V.yes enc V.no list
  refine { R with no := ?_ }
  intro φ h p v hv
  refine (R.no φ h p v hv).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have g : 2 ≤ denominator A C φ := (source_scale_large (paddedSize_large A C φ)).1
  have E := list_sound (stageRate_large A C 0 φ)
    (δ := 1 / (4*(stageRate A C 0 φ : ℝ))) le_rfl (bound φ) (outer φ)
  refine (le_add_of_nonneg_right (by positivity)).trans (E.trans ?_)
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
  apply Nat.cast_le.mpr
  simp only [stageRate,pow_zero,pow_one]
  omega

end
end OuterTest
end General.Compressed

