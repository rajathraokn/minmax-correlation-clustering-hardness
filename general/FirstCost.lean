import FirstPairs

/-! A fixed exponent for the compiler including the two accumulators,
every copy, and every bit of the auxiliary suffix. -/
namespace General.Compressed.NandCode

theorem first_cost (L a q m w W : ℕ) (hL : 2 ≤ L)
    (hq : q ≤ L ^ a) (hm : m ≤ L ^ a) (hw : w ≤ L ^ a) (hW : W ≤ L ^ a) :
    (q * (m + 1) + m) * w + W + 4 + 7 * (q * min w m)
      + 7 * (q * (m + 1) * min w m) ≤ L ^ (3 * a + 6) := by
  -- L^(3a+6) = (L^a)^3 * L^6
  have hpow : L ^ (3 * a + 6) = (L ^ a) ^ 3 * L ^ 6 := by
    rw [pow_add, mul_comm 3 a, pow_mul]
  have h6 : 64 ≤ L ^ 6 := by
    calc (64 : ℕ) = 2 ^ 6 := by norm_num
      _ ≤ L ^ 6 := Nat.pow_le_pow_left hL 6
  have hN : 0 < L ^ a := pow_pos (by omega) a
  rw [hpow]
  generalize L ^ a = N at hq hm hw hW hN ⊢
  -- elementary bounds
  have hmin : min w m ≤ N := le_trans (min_le_right w m) hm
  have hR : m + 1 ≤ 2 * N := by omega
  have h1 : (q * (m + 1) + m) * w ≤ (N * (2 * N) + N) * N :=
    Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul hq hR) hm) hw
  have h2 : q * min w m ≤ N * N := Nat.mul_le_mul hq hmin
  have h3 : q * (m + 1) * min w m ≤ N * (2 * N) * N :=
    Nat.mul_le_mul (Nat.mul_le_mul hq hR) hmin
  have e1 : (N * (2 * N) + N) * N = 2 * N ^ 3 + N ^ 2 := by ring
  have e2 : N * N = N ^ 2 := by ring
  have e3 : N * (2 * N) * N = 2 * N ^ 3 := by ring
  rw [e1] at h1
  rw [e2] at h2
  rw [e3] at h3
  -- powers of N are dominated by N^3 (needs only N ≥ 1)
  have p2 : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have p1 : N ≤ N ^ 3 := by
    calc N = N ^ 1 := (pow_one N).symm
      _ ≤ N ^ 3 := Nat.pow_le_pow_right hN (by norm_num)
  have p0 : 1 ≤ N ^ 3 := pow_pos hN 3
  have key : (q * (m + 1) + m) * w + W + 4 + 7 * (q * min w m)
      + 7 * (q * (m + 1) * min w m) ≤ 64 * N ^ 3 := by
    omega
  calc (q * (m + 1) + m) * w + W + 4 + 7 * (q * min w m)
        + 7 * (q * (m + 1) * min w m) ≤ 64 * N ^ 3 := key
    _ = N ^ 3 * 64 := by ring
    _ ≤ N ^ 3 * L ^ 6 := Nat.mul_le_mul le_rfl h6

end General.Compressed.NandCode
