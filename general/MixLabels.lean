import CslibFrontier.Foundations.Combinatorics.Expander.Mixing

/-! Spectral mixing for the occurrence graph at one proof location.
The loss is independent of the number of symbols. -/
namespace General.Compressed

open Finset Cslib
variable {V D B : Type} [Fintype V] [Fintype D] [Fintype B] [DecidableEq B]

private def bucket (a : V → B) (b : B) := univ.filter fun i => a i = b

private theorem bucket_sum (a : V → B) :
    ∑ b, ((bucket a b).card : ℝ) = Fintype.card V := by
  simp only [bucket,← sum_boole]
  rw [sum_comm]
  simp

private theorem sqrt_am (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x*y) ≤ (x+y)/2 := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_nonneg (x-y)]⟩

/-- At one location, duplicate each incident edge along the ports of G.
Compare arbitrary labels of the copies with a best single answer. -/
theorem mixing_labels [Nonempty V] (G : RotationMap V D) (a c : V → B)
    (b : B) (best : ∀ t, (univ.filter fun i => a i = t).card ≤
      (univ.filter fun i => a i = b).card) :
    (∑ z : V × D, if a z.1 = c (G.neighbor z.1 z.2) then (1:ℝ) else 0) ≤
      Fintype.card D * (((univ.filter fun i => a i = b).card : ℝ) +
        G.spectralExpansion * Fintype.card V) := by
  classical
  let d : ℝ := Fintype.card D
  let n : ℝ := Fintype.card V
  let M : ℝ := (bucket a b).card
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have split : (∑ z : V × D, if a z.1 = c (G.neighbor z.1 z.2) then (1:ℝ) else 0) =
      ∑ t, ((G.interedges (bucket a t) (bucket c t)).card : ℝ) := by
    have e (t : B) : G.interedges (bucket a t) (bucket c t) =
        univ.filter fun z => a z.1 = t ∧ c (G.neighbor z.1 z.2) = t := by
      ext z
      simp [bucket]
    simp_rw [e,← sum_boole]
    rw [sum_comm (s := (univ : Finset B))]
    apply sum_congr rfl
    intro z _
    simp [ite_and,eq_comm]
  rw [split]
  calc
    _ ≤ ∑ t, (d * M / n * (bucket c t).card +
        G.spectralExpansion * d / 2 * ((bucket a t).card + ((bucket c t).card : ℝ))) := by
      apply sum_le_sum
      intro t _
      have h := (le_abs_self _).trans (G.abs_card_interedges_sub_le_mul_sqrt (bucket a t) (bucket c t))
      refine (sub_le_iff_le_add'.mp h).trans (add_le_add ?_ ?_)
      · rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (best t)) hd) (Nat.cast_nonneg _)) hn.le
      · rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left (sqrt_am _ _ (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          (mul_nonneg G.spectralExpansion_nonneg hd)
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib,bucket_sum,bucket_sum]
      change d * M / n * n + G.spectralExpansion * d / 2 * (n + n) =
        d * (M + G.spectralExpansion * n)
      field_simp
      ring

end General.Compressed
