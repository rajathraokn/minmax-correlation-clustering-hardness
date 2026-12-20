import FirstCost

/-! The exponent of the circuit budget is chosen before the plan.
Charge the entire field and every expander port in the slot count. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL

noncomputable def evaluatorPower (a : ℕ) := 2*a + 6 + 3*degreeExponent

noncomputable def compilerPower (a : ℕ) := 3 * evaluatorPower a + 6

theorem evaluator_le (a : ℕ) : a ≤ evaluatorPower a := by
  unfold evaluatorPower
  omega

theorem compiler_le (a : ℕ) : a ≤ compilerPower a := by
  unfold compilerPower
  have := evaluator_le a
  omega

theorem field_cost {L a m r : ℕ} (hL : 2 ≤ L) (hm : m ≤ L^a) (hr : 2*r ≤ L) :
    fieldSize m (2*r) ≤ L^(a+6) := by
  have hm1 : m+1 ≤ L^(a+1) := by
    rw [pow_succ]
    have := Nat.mul_le_mul_left (L^a) hL
    have := Nat.one_le_pow a L (by omega)
    omega
  have hr1 : 2*r+1 ≤ L^2 := by nlinarith
  calc _ ≤ 2*((m+1)*(2*r+1)^2) := (fieldSize_bounds _ _).2.2
       _ ≤ L*(L^(a+1)*(L^2)^2) :=
          Nat.mul_le_mul hL (Nat.mul_le_mul hm1 (Nat.pow_le_pow_left hr1 2))
       _ = _ := by ring

theorem port_cost {L a m r q : ℕ} (hL : 2 ≤ L) (hm : m ≤ L^a) (hr : 2*r ≤ L)
    (hq : q ≤ L^a) : q * fieldSize m (2*r) * wireDegree r ≤ L^evaluatorPower a := by
  have hd : wireDegree r ≤ L^(3*degreeExponent) := by
    rw [pow_mul]
    exact (wireDegree_bound r).trans (Nat.pow_le_pow_left
      (by have := Nat.pow_le_pow_right (n := L) (by omega) (by decide : 2 ≤ 3); nlinarith)
      degreeExponent)
  refine (Nat.mul_le_mul (Nat.mul_le_mul hq (field_cost hL hm hr)) hd).trans ?_
  unfold evaluatorPower
  rw [← pow_add, ← pow_add, show a+(a+6) = 2*a+6 by omega]

namespace OnePassPlan
variable {K d b a : ℕ} (P : OnePassPlan K d b) {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ}
    (V : OuterTest m δ)

def logN (φ : CNF ℕ) := Nat.log 2 (paddedSize P.A P.C φ)

theorem twice_list (φ : CNF ℕ) : 2 * listRate P.A P.C P.D φ ≤ P.logN φ :=
  outer_rate_bound P.rate φ (P.large.trans (le_denominator P.A P.C φ))

theorem logN_large (φ : CNF ℕ) : 2 ≤ P.logN φ :=
  (Nat.mul_le_mul_left 2 (Nat.one_le_pow (P.D+2) _ (stageRate_pos P.A P.C φ))).trans
    (P.twice_list φ)

theorem port_bounds (φ : CNF ℕ) (hm : m φ ≤ (P.logN φ)^a)
    (hq : (V.test φ).slots ≤ (P.logN φ)^a) :
    ((P.links V).test φ).slots ≤ (P.logN φ)^evaluatorPower a ∧
    P.bitsNeeded m φ ≤ (P.logN φ)^evaluatorPower a := by
  refine ⟨port_cost (P.logN_large φ) hm (P.twice_list φ) hq, ?_⟩
  have hf := field_cost (P.logN_large φ) hm (P.twice_list φ)
  have he : a+6 ≤ evaluatorPower a := by unfold evaluatorPower; omega
  exact (Nat.log_lt_self 2 (fieldSize_bounds _ _).1.ne_zero).trans_le
    (hf.trans (Nat.pow_le_pow_right (by have := P.logN_large φ; omega) he))

end OnePassPlan
end General.Compressed
