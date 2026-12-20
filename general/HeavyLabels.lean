import Shared

namespace General.Compressed.Decoder
open Finset

theorem list_bound {A R : Type*} [Fintype R] [Nonempty R] [DecidableEq A]
    (T : Finset A) (hit : A → R → ℝ) (hhit : ∀ a r, hit a r = 0 ∨ hit a r = 1)
    (τ : ℝ) (hτ : 0 < τ)
    (hdeg : ∀ a ∈ T, τ * (Fintype.card R : ℝ) ≤ ∑ r, hit a r)
    (hpair : ∀ a ∈ T, ∀ b ∈ T, a ≠ b →
      ∑ r, hit a r * hit b r ≤ (τ ^ 2 / 2) * (Fintype.card R : ℝ)) :
    (T.card : ℝ) * τ ^ 2 ≤ 2 := by
  have hN : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos
  -- first moment
  have hS : (T.card : ℝ) * τ * (Fintype.card R : ℝ) ≤ ∑ r, ∑ a ∈ T, hit a r := by
    rw [Finset.sum_comm]
    have h : ∑ a ∈ T, τ * (Fintype.card R : ℝ) ≤ ∑ a ∈ T, ∑ r, hit a r :=
      Finset.sum_le_sum hdeg
    rw [Finset.sum_const, nsmul_eq_mul] at h
    simpa only [mul_assoc] using h
  -- diagonal bound
  have hdiag : ∀ a, ∑ r, hit a r * hit a r ≤ (Fintype.card R : ℝ) := by
    intro a
    have h1 : ∀ r ∈ (Finset.univ : Finset R), hit a r * hit a r ≤ (1 : ℝ) := by
      intro r _
      rcases hhit a r with h | h <;> rw [h] <;> norm_num
    calc ∑ r, hit a r * hit a r ≤ ∑ r : R, (1 : ℝ) := Finset.sum_le_sum h1
      _ = (Fintype.card R : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  -- row bound
  have hrow : ∀ a ∈ T, ∑ b ∈ T, ∑ r, hit a r * hit b r ≤
      (Fintype.card R : ℝ) + ((T.card : ℝ) - 1) * ((τ ^ 2 / 2) * (Fintype.card R : ℝ)) := by
    intro a ha
    rw [← Finset.add_sum_erase T _ ha]
    have hc : ((T.erase a).card : ℝ) + 1 = T.card := by
      exact_mod_cast Finset.card_erase_add_one ha
    have h2 : ∑ b ∈ T.erase a, ∑ r, hit a r * hit b r ≤
        ∑ b ∈ T.erase a, (τ ^ 2 / 2) * (Fintype.card R : ℝ) := by
      apply Finset.sum_le_sum
      intro b hb
      exact hpair a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm
    rw [Finset.sum_const, nsmul_eq_mul] at h2
    have h3 := hdiag a
    have hce : ((T.erase a).card : ℝ) = (T.card : ℝ) - 1 := by linarith
    rw [hce] at h2
    exact add_le_add h3 h2
  -- second moment identity
  have hQ : ∑ r, (∑ a ∈ T, hit a r) ^ 2 = ∑ a ∈ T, ∑ b ∈ T, ∑ r, hit a r * hit b r := by
    have hsq : ∀ r, (∑ a ∈ T, hit a r) ^ 2 = ∑ a ∈ T, ∑ b ∈ T, hit a r * hit b r := by
      intro r
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]
    calc ∑ r, (∑ a ∈ T, hit a r) ^ 2
        = ∑ r, ∑ a ∈ T, ∑ b ∈ T, hit a r * hit b r :=
          Finset.sum_congr rfl (fun r _ => hsq r)
      _ = ∑ a ∈ T, ∑ r, ∑ b ∈ T, hit a r * hit b r := Finset.sum_comm
      _ = ∑ a ∈ T, ∑ b ∈ T, ∑ r, hit a r * hit b r :=
          Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
  have hQle : ∑ r, (∑ a ∈ T, hit a r) ^ 2 ≤
      (T.card : ℝ) * ((Fintype.card R : ℝ) +
        ((T.card : ℝ) - 1) * ((τ ^ 2 / 2) * (Fintype.card R : ℝ))) := by
    rw [hQ]
    have h := Finset.sum_le_sum hrow
    rw [Finset.sum_const, nsmul_eq_mul] at h
    exact h
  -- sum of squares nonnegativity
  have hexp : ∑ r, ((∑ a ∈ T, hit a r) - (T.card : ℝ) * τ) ^ 2 =
      ∑ r, (∑ a ∈ T, hit a r) ^ 2 - 2 * ((T.card : ℝ) * τ) * ∑ r, ∑ a ∈ T, hit a r
        + (Fintype.card R : ℝ) * ((T.card : ℝ) * τ) ^ 2 := by
    have e1 : ∑ r, ((∑ a ∈ T, hit a r) - (T.card : ℝ) * τ) ^ 2 =
        ∑ r, ((∑ a ∈ T, hit a r) ^ 2 - 2 * ((T.card : ℝ) * τ) * (∑ a ∈ T, hit a r)
          + ((T.card : ℝ) * τ) ^ 2) :=
      Finset.sum_congr rfl (fun r _ => by ring)
    rw [e1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hnn : 0 ≤ ∑ r, ((∑ a ∈ T, hit a r) - (T.card : ℝ) * τ) ^ 2 :=
    Finset.sum_nonneg (fun r _ => sq_nonneg _)
  rw [hexp] at hnn
  have hnτ : 0 ≤ 2 * ((T.card : ℝ) * τ) := by positivity
  have h2 : 2 * ((T.card : ℝ) * τ) * ((T.card : ℝ) * τ * (Fintype.card R : ℝ)) ≤
      2 * ((T.card : ℝ) * τ) * ∑ r, ∑ a ∈ T, hit a r :=
    mul_le_mul_of_nonneg_left hS hnτ
  have key : 0 ≤ (T.card : ℝ) * (Fintype.card R : ℝ) * (2 - τ ^ 2 - (T.card : ℝ) * τ ^ 2) := by
    linarith only [hnn, hQle, h2]
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [h0]; norm_num
  · have hn : (0 : ℝ) < T.card := by exact_mod_cast hpos
    have hnN : 0 < (T.card : ℝ) * (Fintype.card R : ℝ) := mul_pos hn hN
    have last := nonneg_of_mul_nonneg_right key hnN
    linarith only [last, sq_nonneg τ]

end General.Compressed.Decoder
