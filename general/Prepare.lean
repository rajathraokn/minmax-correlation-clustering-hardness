import PickPlan
import FieldOuter
import ListFinish

/-! Prepare a uniform outer test for a single call to a padded decoder.
The starting agreement bound is reciprocal in the input logarithm.
No small alphabet or regular incidence order is assumed at the start. -/
namespace General.Compressed.OnePassPlan

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {K d b : ℕ} (P : OnePassPlan K d b) {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ}
    (V : OuterTest m δ)

def compact := V.compress (unary_mul' (const 2) (listRate_poly P.A P.C P.D))

noncomputable def links := (P.compact V).wiring P.A P.C P.D

def bitsNeeded (m : CNF ℕ → ℕ) (φ : CNF ℕ) :=
  Nat.log 2 (fieldSize (m φ) (2 * listRate P.A P.C P.D φ)) + 1

theorem bitsNeeded_poly (dim : ComputableInPolyTime m encCNF encUnary) :
    ComputableInPolyTime (P.bitsNeeded m) encCNF encUnary :=
  unary_add' (unary_log_two.comp (fieldSize_poly dim
    (unary_mul' (const 2) (listRate_poly P.A P.C P.D)))) (const 1)

theorem compact_short (φ : CNF ℕ) (i j : ℕ) (x : Cube (m φ)) :
    Short (P.bitsNeeded m φ) (((P.links V).test φ).answer i j x) :=
  V.compress_short (unary_mul' (const 2) (listRate_poly P.A P.C P.D))
    φ i (j / (P.links V).degree φ) x

theorem compact_error (φ : CNF ℕ)
    (outer : δ φ ≤ 1 / (Nat.log 2 (paddedSize P.A P.C φ) : ℝ)) :
    δ φ + 1 / (((2 * listRate P.A P.C P.D φ : ℕ) : ℝ)+1) ≤
      1 / (listRate P.A P.C P.D φ : ℝ) := by
  have large := outer_rate_bound P.rate φ (P.large.trans (le_denominator P.A P.C φ))
  have p : 0 < (listRate P.A P.C P.D φ : ℝ) :=
    Nat.cast_pos.mpr (Nat.pow_pos (stageRate_pos P.A P.C φ))
  have pos : 0 < ((2 * listRate P.A P.C P.D φ : ℕ) : ℝ) := by push_cast; positivity
  have a := outer.trans (one_div_le_one_div_of_le pos (Nat.cast_le.mpr large))
  have c := one_div_le_one_div_of_le pos (le_add_of_nonneg_right zero_le_one)
  refine (add_le_add a c).trans ?_
  push_cast
  field_simp
  linarith

end General.Compressed.OnePassPlan
