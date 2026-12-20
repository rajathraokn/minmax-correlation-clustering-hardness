import LineGeometry

/-! A uniformly sampled point on a random line through x is biased
toward x. Keep the repeated center explicit in the correction step. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

def pivot (x : Vec F n) (z : F) (hz : z ≠ 0) : Equiv.Perm (Vec F n) where
  toFun v := x + z • v
  invFun y := z⁻¹ • (y - x)
  left_inv v := by simp [inv_smul_smul₀ hz]
  right_inv y := by simp [smul_inv_smul₀ hz]

theorem pencil_sum (x : Vec F n) (g : Vec F n → ℝ) :
    (∑ v : Vec F n, ∑ z : F, g (line (x,v) z)) =
      Fintype.card (Vec F n) * g x + ((Fintype.card F : ℝ)-1) * ∑ y, g y := by
  rw [sum_comm,← add_sum_erase _ _ (mem_univ (0 : F))]
  have rest : (∑ z ∈ univ.erase (0 : F), ∑ v : Vec F n, g (line (x,v) z)) =
      ∑ _z ∈ univ.erase (0 : F), ∑ y, g y := by
    refine sum_congr rfl fun z hz => ?_
    exact Equiv.sum_comp (pivot x z (ne_of_mem_erase hz)) g
  rw [rest,sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,
    Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F),Nat.cast_one]
  simp [line]

/-- Every noncenter point is counted q−1 times. Each direction has
the same multiplicity as its nonzero scalar multiples. -/
theorem pencil_nonzero (x : Vec F n) (g : Vec F n → ℝ) :
    (∑ v ∈ univ.erase (0 : Vec F n), ∑ z : F, g (line (x,v) z)) =
      ((Fintype.card (Vec F n) : ℝ) - Fintype.card F) * g x +
      ((Fintype.card F : ℝ)-1) * ∑ y, g y := by
  have h := pencil_sum x g
  rw [← add_sum_erase _ _ (mem_univ (0 : Vec F n))] at h
  have center : ∑ z : F, g (line (x,0) z) = Fintype.card F * g x := by simp [line]
  rw [center] at h
  linarith only [h]

theorem pencil_transfer (x : Vec F n) (g : Vec F n → ℝ) (gx : g x = 1)
    (nonneg : ∀ y, 0 ≤ g y) {a : ℝ} (ha : a ≤ 1)
    (h : a * ((Fintype.card (Vec F n) : ℝ)-1) * Fintype.card F ≤
      ∑ v ∈ univ.erase (0 : Vec F n), ∑ z : F, g (line (x,v) z)) :
    (a - 1 / Fintype.card F) * Fintype.card (Vec F n) ≤ ∑ y, g y := by
  rw [pencil_nonzero,gx] at h
  have pos : 0 < (Fintype.card F : ℝ) := by positivity
  apply le_of_mul_le_mul_right _ pos
  rw [mul_right_comm,sub_mul,div_mul_cancel₀ _ pos.ne']
  linarith only [h,mul_le_mul_of_nonneg_right ha pos.le,
    show 0 ≤ ∑ y, g y from sum_nonneg (fun y _ => nonneg y)]

end General.Compressed.LineTest
