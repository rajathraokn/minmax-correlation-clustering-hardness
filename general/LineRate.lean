import LineSound

namespace General.Compressed.LineTest

theorem normalize
    (ε τ D q s H N d E mass : ℝ)
    (hτ : 0 < τ)
    (hq : 0 < q) (hs : 0 < s) (hN : 0 < N)
    (h1 : d / q ≤ ε * τ ^ 2 / 12)
    (h2 : D / s ≤ ε * τ ^ 2 / 12)
    (h3 : H / N ≤ ε * τ ^ 2 / 12)
    (hE : E ≤ ε / 2 * N * q)
    (hm : mass ≤ s * E + 2 / τ ^ 2 * (N * (s * d + D * q) + H * s * q)) :
    mass ≤ ε * N * s * q := by
  have hτ2 : 0 < τ ^ 2 := by positivity
  -- clear the denominators in the three hypotheses
  have h1' : d ≤ ε * τ ^ 2 / 12 * q := (div_le_iff₀ hq).mp h1
  have h2' : D ≤ ε * τ ^ 2 / 12 * s := (div_le_iff₀ hs).mp h2
  have h3' : H ≤ ε * τ ^ 2 / 12 * N := (div_le_iff₀ hN).mp h3
  -- bound the bracketed term
  have key : N * (s * d + D * q) + H * s * q ≤ ε * τ ^ 2 / 4 * (N * s * q) := by
    have a : N * s * d ≤ N * s * (ε * τ ^ 2 / 12 * q) :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have b : N * q * D ≤ N * q * (ε * τ ^ 2 / 12 * s) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    have c : s * q * H ≤ s * q * (ε * τ ^ 2 / 12 * N) :=
      mul_le_mul_of_nonneg_left h3' (by positivity)
    linarith only [a, b, c]
  -- multiply by 2/τ²
  have step : 2 / τ ^ 2 * (N * (s * d + D * q) + H * s * q) ≤ ε / 2 * (N * s * q) := by
    calc 2 / τ ^ 2 * (N * (s * d + D * q) + H * s * q)
        ≤ 2 / τ ^ 2 * (ε * τ ^ 2 / 4 * (N * s * q)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = ε / 2 * (N * s * q) := by
          field_simp
          ring
  -- bound the s·E term
  have sE : s * E ≤ s * (ε / 2 * N * q) := mul_le_mul_of_nonneg_left hE hs.le
  linarith only [hm, step, sE]

end General.Compressed.LineTest
