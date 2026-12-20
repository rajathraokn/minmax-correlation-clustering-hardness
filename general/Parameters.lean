import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

/-! Discrete parameters for the growing gap. All logarithms round down. -/
namespace General.Compressed

def scale (N : ℕ) : ℕ :=
  Nat.sqrt (Nat.log 2 N / (Nat.log 2 (Nat.log 2 N) + 1))

variable {N n d : ℕ}

theorem scale_pos (hN : 2 ≤ N) : 1 ≤ scale N := by
  have pos := Nat.log_pos (by decide : 1 < 2) hN
  exact Nat.sqrt_pos.mpr (Nat.div_pos (Nat.log_lt_self 2 pos.ne') (Nat.succ_pos _))

/-- Both roundings in the scale are accounted for by a single factor of four
in the polynomial degree. -/
theorem scale_poly (hN : 2 ≤ N) (C : ℕ) :
    (scale N + 1)^(C * (scale N + 1)^2) ≤ N^(4*C) := by
  let L := Nat.log 2 N
  let D := Nat.log 2 L + 1
  have small : scale N ≤ L := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have size : scale N + 1 ≤ 2^D :=
    (Nat.succ_le_succ small).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L)
  have sq : (scale N)^2 * D ≤ L :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mp (Nat.sqrt_le' _)
  have step : scale N + 1 ≤ 2 * scale N := by have := scale_pos hN; omega
  calc
    _ ≤ (2^D)^(C * (2 * scale N)^2) :=
      (Nat.pow_le_pow_left size _).trans
        (Nat.pow_le_pow_right (Nat.pow_pos (by decide))
          (Nat.mul_le_mul_left C (Nat.pow_le_pow_left step 2)))
    _ = (2^((scale N)^2 * D))^(4*C) := by
      rw [← Nat.pow_mul, ← Nat.pow_mul]
      congr 1
      ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_le_of_le_log (by omega) sq) _

/-- Transferring the bound to a graph with between N and N^d vertices
costs a factor d. The additive one inside the second log is retained. -/
theorem scale_gap (lo : N ≤ n) (hi : n ≤ N^d) :
    Nat.log 2 n ≤ d * (scale N + 1)^2 * (Nat.log 2 (Nat.log 2 n) + 1) := by
  let L := Nat.log 2 N
  let D := Nat.log 2 L + 1
  have sq : L + 1 ≤ (scale N + 1)^2 * D :=
    (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_sqrt' (L / D))
  have hd : D ≤ Nat.log 2 (Nat.log 2 n) + 1 :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.log_mono_right lo))
  calc
    _ ≤ Nat.log 2 ((2^(L+1))^d) := Nat.log_mono_right
      (hi.trans (Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le d))
    _ = d * (L+1) := by rw [← Nat.pow_mul, Nat.log_pow (by decide), Nat.mul_comm]
    _ ≤ d * ((scale N + 1)^2 * (Nat.log 2 (Nat.log 2 n) + 1)) :=
      Nat.mul_le_mul_left d (sq.trans (Nat.mul_le_mul_left _ hd))
    _ = _ := (Nat.mul_assoc ..).symm

/-- An explicit threshold suffices for every fixed lower bound on the scale. -/
theorem scale_large (k : ℕ) (hN : 2^(2^(2*k^2 + 1)) ≤ N) : k ≤ scale N := by
  let L := Nat.log 2 N
  let M := Nat.log 2 L
  have hL : 2^(2*k^2 + 1) ≤ L := Nat.le_log_of_pow_le (by decide) hN
  have hM : 2*k^2 + 1 ≤ M := Nat.le_log_of_pow_le (by decide) hL
  let j := M - k^2 - 1
  have h₁ : k^2 ≤ 2^(k^2) := Nat.lt_two_pow_self.le
  have h₂ : M+1 ≤ 2 * 2^j := by
    have := Nat.lt_two_pow_self (n := j)
    unfold j at *
    omega
  apply Nat.le_sqrt'.mpr
  apply (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr
  calc
    k^2 * (M+1) ≤ 2^(k^2) * (2 * 2^j) := Nat.mul_le_mul h₁ h₂
    _ = 2^M := by rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add,
      show k^2 + 1 + j = M by unfold j; omega]
    _ ≤ L := Nat.pow_log_le_self _ (Nat.ne_of_gt ((Nat.pow_pos (by decide)).trans_le hL))

end General.Compressed
