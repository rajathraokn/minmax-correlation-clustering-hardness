import LinePlane

/-! Pairwise independent evaluations on an affine line, including
constant lines. Used both for the directions in an affine plane and
for the agreement set of a bivariate polynomial. -/
namespace General.Compressed.LineTest
open Finset
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]

def pairEval (t s : F) (ne : t ≠ s) : Equiv.Perm (V × V) where
  toFun p := (p.1 + t • p.2,p.1 + s • p.2)
  invFun z :=
    let c := (t-s)⁻¹ • (z.1-z.2)
    (z.1 - t • c,c)
  left_inv := by
    rintro ⟨b,c⟩
    have e : b+t • c-(b+s • c) = (t-s) • c := by rw [sub_smul]; abel
    dsimp
    rw [e,inv_smul_smul₀ (sub_ne_zero.mpr ne),add_sub_cancel_right]
  right_inv := by
    rintro ⟨x,y⟩
    refine Prod.ext (sub_add_cancel _ _) ?_
    change x-t • ((t-s)⁻¹ • (x-y))+s • ((t-s)⁻¹ • (x-y)) = y
    have h := smul_inv_smul₀ (sub_ne_zero.mpr ne) (x-y)
    rw [sub_smul] at h
    generalize (t-s)⁻¹ • (x-y) = w at h ⊢
    rw [show t • w = x-y+s • w from sub_eq_iff_eq_add.mp h]
    abel

variable [Fintype F] [Fintype V]

theorem line_variance (f : V → ℝ) (zero : ∑ x, f x = 0) (one : ∀ x, f x ^ 2 ≤ 1) :
    (∑ p : V × V, (∑ t : F, f (p.1 + t • p.2))^2) ≤
      (Fintype.card F : ℝ) * (Fintype.card V : ℝ)^2 := by
  classical
  let G := fun (t s : F) (p : V × V) => f (p.1+t • p.2) * f (p.1+s • p.2)
  have cross (t s : F) (ne : t ≠ s) : ∑ p, G t s p = 0 := by
    have e : ∑ p, G t s p = ∑ p : V × V, f p.1 * f p.2 :=
      Equiv.sum_comp (pairEval t s ne) (fun p => f p.1 * f p.2)
    rw [e,Fintype.sum_prod_type,← sum_mul_sum,zero,zero_mul]
  have row (t : F) : ∑ s, ∑ p, G t s p ≤ (Fintype.card V : ℝ)^2 := by
    rw [sum_eq_single t (fun s _ h => cross t s h.symm) (by simp)]
    have b : ∑ p, G t t p ≤ ∑ _p : V × V, (1 : ℝ) :=
      sum_le_sum fun p _ => by simpa only [G,pow_two] using one (p.1+t • p.2)
    simpa [pow_two] using b
  simp_rw [pow_two,sum_mul_sum]
  rw [sum_comm]
  have h := sum_le_sum (s := univ) fun t _ => (sum_comm.trans_le (row t))
  simpa only [sum_const,card_univ,nsmul_eq_mul,G,pow_two] using h

theorem sampler (w : V → ℝ) (lo : ∀ x, 0 ≤ w x) (hi : ∀ x, w x ≤ 1)
    {t r : ℝ} (hr : 0 ≤ r) (mean : (t+r) * Fintype.card V ≤ ∑ x, w x) :
    ((univ.filter fun p : V × V => (∑ z : F, w (p.1+z • p.2)) < t*Fintype.card F).card : ℝ) *
      (r * Fintype.card F)^2 ≤ (Fintype.card F : ℝ) * (Fintype.card V : ℝ)^2 := by
  let μ := (∑ x, w x) / Fintype.card V
  have pm : 0 ≤ μ := div_nonneg (sum_nonneg fun x _ => lo x) (by positivity)
  have pos : 0 < (Fintype.card V : ℝ) := by positivity
  have um : μ ≤ 1 := by
    apply (div_le_iff₀ pos).mpr
    simpa using (sum_le_sum (s := univ) fun x _ => hi x)
  have m : t+r ≤ μ := (le_div_iff₀ pos).mpr mean
  let f := fun x => w x - μ
  have zero : ∑ x, f x = 0 := by
    simp only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,μ,
      mul_div_cancel₀ _ pos.ne',sub_self]
  have one (x : V) : f x ^ 2 ≤ 1 := by
    have a : -1 ≤ f x := by unfold f; linarith [lo x]
    have b : f x ≤ 1 := by unfold f; linarith [hi x]
    nlinarith
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum (fun p hp => ?_)) ((sum_le_sum_of_subset_of_nonneg
    (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans (line_variance (F := F) f zero one))
  have low := (mem_filter.mp hp).2
  rw [← neg_sq (∑ z : F, f (p.1 + z • p.2))]
  apply pow_le_pow_left₀ (by positivity)
  simp only [f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  linarith only [low,mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α := ℝ) (Fintype.card F))]

end General.Compressed.LineTest
