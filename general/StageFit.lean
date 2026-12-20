import FixedDepth
import Regularize

/-! Accounting for the actual rotation degree when passing from r³ to r. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

theorem cube_degree {r : ℕ} (hr : 32 ≤ r) :
    wireDegree (r^3) ≤ r^(4 * degreeExponent) := by
  refine (wireDegree_bound _).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [show (4 : ℕ) = 3 + 1 from rfl, pow_succ r 3]
  have h : 1 ≤ r^3 := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left (r^3) (le_trans (by decide : 4 ≤ 32) hr)]

theorem stage_fit {r C s b : ℕ} (hr : 32 ≤ r) (hc : 8 * degreeExponent + 2 ≤ C)
    (hs : s ≤ r^(C/2)) (hb : b ≤ r^(C/2)) :
    s + wireDegree (r^3)*b ≤ r^C := by
  have pos : 0 < r := by omega
  have h₁ : s ≤ r^(C-1) := hs.trans (Nat.pow_le_pow_right pos (by omega))
  have h₂ : wireDegree (r^3)*b ≤ r^(C-1) := by
    refine (Nat.mul_le_mul (cube_degree hr) hb).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ r by omega)).trans_eq (by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ C)])

theorem final_fit {A C s b : ℕ} (φ : CNF ℕ)
    (ha : 16^C ≤ A) (hc : 8 * degreeExponent + 2 ≤ C)
    (hs : s ≤ stageRate A C 0 φ ^ (C/2)) (hb : b ≤ stageRate A C 0 φ ^ (C/2)) :
    s + wireDegree (stageRate A C 1 φ)*b ≤ bitBudget A C φ := by
  rw [stageRate_succ]
  refine (stage_fit (stageRate_large _ _ _ _) hc hs hb).trans ?_
  simp only [stageRate,pow_zero,pow_one,mul_pow]
  exact Nat.mul_le_mul_right _ ha

theorem stage_sound {r : ℕ} (hr : 32 ≤ r) {δ Δ : ℝ} {L : ℕ}
    (inner : δ ≤ 1/(4*(r:ℝ))) (list : L ≤ 8*r) (outer : Δ ≤ 1/((r^3 : ℕ) : ℝ)) :
    δ + (L:ℝ) * (Δ + 1 / (((r^3 : ℕ) : ℝ)+1)) + 1 / (((4*r : ℕ) : ℝ)+1) ≤ 1/(r:ℝ) := by
  have h : (32:ℝ) ≤ r := by exact_mod_cast hr
  have p : (0:ℝ) < r := by linarith
  push_cast at outer ⊢
  exact stage_error h inner (by exact_mod_cast list) (by positivity) outer
    (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by norm_num)))
    (one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (by norm_num)))

end General.Compressed
