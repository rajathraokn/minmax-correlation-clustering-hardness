import StageFit

/-! Generalization of `StageFit` from list size `8r` and outer rate `r³`
to list size `L ≤ r^D` and outer rate `r^(D+2)`. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

theorem list_degree {r : ℕ} (hr : 32 ≤ r) (D : ℕ) :
    wireDegree (r^(D+2)) ≤ r^((D+3)*degreeExponent) := by
  refine (wireDegree_bound _).trans ?_
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ r (D+2)]
  have h : 1 ≤ r^(D+2) := Nat.one_le_pow _ _ (by omega)
  nlinarith [Nat.mul_le_mul_left (r^(D+2)) (le_trans (by decide : 4 ≤ 32) hr)]

theorem list_fit {r C s b D : ℕ} (hr : 32 ≤ r) (hc : 2*((D+3)*degreeExponent)+2 ≤ C)
    (hs : s ≤ r^(C/2)) (hb : b ≤ r^(C/2)) :
    s + wireDegree (r^(D+2))*b ≤ r^C := by
  have pos : 0 < r := by omega
  have h₁ : s ≤ r^(C-1) := hs.trans (Nat.pow_le_pow_right pos (by omega))
  have h₂ : wireDegree (r^(D+2))*b ≤ r^(C-1) := by
    refine (Nat.mul_le_mul (list_degree hr D) hb).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right pos (by omega)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left _ (show 2 ≤ r by omega)).trans_eq (by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ C)])

theorem list_final_fit {A C s b D : ℕ} (φ : CNF ℕ)
    (ha : 16^C ≤ A) (hc : 2*((D+3)*degreeExponent)+2 ≤ C)
    (hs : s ≤ stageRate A C 0 φ ^ (C/2)) (hb : b ≤ stageRate A C 0 φ ^ (C/2)) :
    s + wireDegree ((stageRate A C 0 φ)^(D+2))*b ≤ bitBudget A C φ := by
  refine (list_fit (stageRate_large _ _ _ _) hc hs hb).trans ?_
  simp only [stageRate,pow_zero,pow_one,mul_pow]
  exact Nat.mul_le_mul_right _ ha

theorem list_sound {r D : ℕ} (hr : 32 ≤ r) {δ Δ : ℝ} {L : ℕ}
    (inner : δ ≤ 1/(4*(r:ℝ))) (list : L ≤ r^D) (outer : Δ ≤ 1/((r^(D+2) : ℕ) : ℝ)) :
    δ + (L:ℝ) * (Δ + 1 / (((r^(D+2) : ℕ) : ℝ)+1)) + 1 / (((4*r : ℕ) : ℝ)+1)
      ≤ 1/(r:ℝ) := by
  have h : (32:ℝ) ≤ r := by exact_mod_cast hr
  have p : (0:ℝ) < r := by linarith
  push_cast at outer ⊢
  have R : (0:ℝ) < (r:ℝ)^(D+2) := by positivity
  have hL : (L:ℝ) ≤ (r:ℝ)^D := by exact_mod_cast list
  have sum : Δ + 1/((r:ℝ)^(D+2)+1) ≤ 2/(r:ℝ)^(D+2) := by
    have e := one_div_le_one_div_of_le R (le_add_of_nonneg_right (zero_le_one' ℝ))
    have two : 2/(r:ℝ)^(D+2) = 1/(r:ℝ)^(D+2) + 1/(r:ℝ)^(D+2) := by ring
    linarith
  have prod : (L:ℝ) * (Δ + 1/((r:ℝ)^(D+2)+1)) ≤ 2/(r:ℝ)^2 := by
    calc (L:ℝ) * (Δ + 1/((r:ℝ)^(D+2)+1))
        ≤ (L:ℝ) * (2/(r:ℝ)^(D+2)) := mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg _)
      _ ≤ (r:ℝ)^D * (2/(r:ℝ)^(D+2)) := mul_le_mul_of_nonneg_right hL (by positivity)
      _ = 2/(r:ℝ)^2 := by rw [pow_add]; field_simp
  have last : 1 / (4*(r:ℝ)+1) ≤ 1 / (4*(r:ℝ)) :=
    one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right zero_le_one)
  refine (add_le_add (add_le_add inner prod) last).trans ?_
  field_simp
  nlinarith

end General.Compressed
