import SeedRound
import SeedPurify

/-! From squared marginal mass to an overlap estimate. Purification and
common-threshold rounding are the only game-specific ingredients. -/
namespace General.Compressed

open Finset

private theorem seed_scalar {δ : ℝ} (hd : 0 ≤ δ) (x y : ℝ) :
    2 * Real.sqrt δ * (x*y) ≤ min (x^2) (y^2) + δ * (x^2 + y^2) := by
  have one (a b : ℝ) : 2 * Real.sqrt δ * (a*b) ≤ a^2 + δ * (a^2 + b^2) := by
    calc
      _ ≤ 2 * Real.sqrt δ * (a*b) + ((a - Real.sqrt δ * b)^2 + δ * a^2) :=
        le_add_of_nonneg_right (add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _)))
      _ = _ := by
        rw [sub_sq, mul_pow, Real.sq_sqrt hd]
        ring
  rw [min_def]
  split
  · exact one x y
  · rw [mul_comm x y, add_comm (x^2)]
    exact one y x

private theorem seed_row {Ω : Type} [Fintype Ω] {δ M : ℝ} (hd : 0 ≤ δ)
    (x y : Ω → ℝ) (hx : ∑ o, (x o)^2 ≤ M) (hy : ∑ o, (y o)^2 ≤ M)
    (P : Ω → Prop) [DecidablePred P] :
    2 * Real.sqrt δ * (∑ o, if P o then x o * y o else 0) ≤
      (∑ o, if P o then min ((x o)^2) ((y o)^2) else 0) + δ * (M+M) := by
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add hx hy) hd) _)
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro o _
  split
  · exact seed_scalar hd _ _
  · rw [mul_zero,zero_add]
    exact mul_nonneg hd (add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- The weighted value of a seeded strategy is at most twice the square
root of the deterministic value times the marginal square-mass bound. -/
theorem seed_bound {U A I Ω : Type} [Fintype I] [Fintype Ω] [Fintype A] [Nonempty A]
    (l r : I → U) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (R : I → A → A → Prop) [∀ i, DecidableRel (R i)]
    (δ M : ℝ) (hd : 0 < δ) (hM : 0 ≤ M)
    (bound : ∀ f g : U → A,
      (∑ i, w i * (if R i (f (l i)) (g (r i)) then (1:ℝ) else 0)) ≤ δ)
    (p q : U → Ω → A → ℝ) (hp : ∀ u o a, 0 ≤ p u o a) (hq : ∀ u o a, 0 ≤ q u o a)
    (lp : ∀ u, ∑ o, (∑ a, p u o a)^2 ≤ M) (lq : ∀ u, ∑ o, (∑ a, q u o a)^2 ≤ M) :
    (∑ i, w i * ∑ o, ∑ a, ∑ c, if R i a c then p (l i) o a * q (r i) o c else 0) ≤
      (2 * Real.sqrt δ) * M := by
  obtain ⟨f,g,pure⟩ := seed_purify l r w R p q hp hq
  let x := fun u o => ∑ a, p u o a
  let y := fun u o => ∑ a, q u o a
  let overlap := fun i => ∑ o, if R i (f (l i) o) (g (r i) o)
    then min ((x (l i) o)^2) ((y (r i) o)^2) else 0
  have rounded : ∑ i, w i * overlap i ≤ 2*M*δ :=
    seed_round l r w hw R δ M hM bound (fun u o => (x u o)^2) (fun u o => (y u o)^2)
      (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _) lp lq f g
  refine pure.trans (le_of_mul_le_mul_left ?_ (mul_pos (by positivity : (0:ℝ) < 2)
    (Real.sqrt_pos.mpr hd)))
  calc
    _ ≤ ∑ i, w i * (overlap i + δ * (M+M)) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (seed_row hd.le (x (l i)) (y (r i)) (lp _) (lq _)
        (fun o => R i (f (l i) o) (g (r i) o))) (hw i)
    _ = (∑ i, w i * overlap i) + (∑ i, w i) * (δ * (M+M)) := by
      simp only [mul_add,sum_add_distrib,sum_mul]
    _ ≤ 2*M*δ + 1 * (δ * (M+M)) :=
      add_le_add rounded (mul_le_mul_of_nonneg_right hs (mul_nonneg hd.le (add_nonneg hM hM)))
    _ = _ := by
      rw [← mul_assoc (2 * Real.sqrt δ),← sq,mul_pow,Real.sq_sqrt hd.le]
      ring

end General.Compressed
