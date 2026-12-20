import OuterTest
import ModRun
import PadLower

/-! The bit width of the chosen prime field fits the final budget
`r^(C/2)` whenever the outer predicate has polylogarithmic width. Only
elementary inequalities are used; no PCP is assumed. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The input-size logarithm raised to `K` is at most `r^((4*(C+1)+1)*K)`
for the base rate `r = 16*g`, as in the proof of `fixed_depth`. -/
theorem log_pow_le_stageRate (A C K : ℕ) (φ : CNF ℕ) :
    (Nat.log 2 (paddedSize A C φ))^K ≤ (stageRate A C 0 φ)^((4*(C+1)+1)*K) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (log_padded_le_rate A C φ) K

/-- Pure arithmetic core: a field of size at most `2(m+1)(2r^(D+2)+1)^2`
has at most `r^2` bits once `r ≥ 32` dominates the exponents. -/
theorem field_width_core {r m p E D : ℕ} (r32 : 32 ≤ r) (hm : m ≤ r^E)
    (hp : p ≤ 2*((m+1)*(2*r^(D+2)+1)^2)) (hp0 : p ≠ 0)
    (hlarge : E + 2*(D+4) + 6 ≤ r) :
    Nat.log 2 p < r^2 := by
  have h1 : m + 1 ≤ 2 * r^E := by
    have := Nat.one_le_pow E r (by omega); omega
  have h2 : 2*r^(D+2)+1 ≤ 3*r^(D+2) := by
    have := Nat.one_le_pow (D+2) r (by omega); omega
  have h36 : 36 ≤ r^2 := by nlinarith
  have bound : p ≤ r^r := by
    calc p ≤ 2*((m+1)*(2*r^(D+2)+1)^2) := hp
      _ ≤ 2*((2*r^E)*(3*r^(D+2))^2) := by gcongr
      _ = 36 * r^(E+2*(D+2)) := by ring
      _ ≤ r^2 * r^(E+2*(D+2)) := Nat.mul_le_mul_right _ h36
      _ = r^(E+2*(D+2)+2) := by ring
      _ ≤ r^r := Nat.pow_le_pow_right (by omega) (by omega)
  have hrr : r^r < 2^(r^2) := by
    calc r^r < (2^r)^r := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
      _ = 2^(r^2) := by rw [← pow_mul, sq]
  exact Nat.log_lt_of_lt_pow hp0 (bound.trans_lt hrr)

theorem field_width {A C D K : ℕ} (φ : CNF ℕ) (m : ℕ)
    (hm : m ≤ (Nat.log 2 (paddedSize A C φ))^K) (hc : 4 ≤ C)
    (hlarge : (4*(C+1)+1)*K + 2*(D+4) + 6 ≤ stageRate A C 0 φ) :
    Nat.log 2 (fieldSize m (2*listRate A C D φ)) + 1 ≤ (stageRate A C 0 φ)^(C/2) := by
  have r32 : 32 ≤ stageRate A C 0 φ := stageRate_large A C 0 φ
  have hmE := hm.trans (log_pow_le_stageRate A C K φ)
  have fb := fieldSize_bounds m (2*listRate A C D φ)
  have hp : fieldSize m (2*listRate A C D φ) ≤
      2*((m+1)*(2*(stageRate A C 0 φ)^(D+2)+1)^2) := by
    have := fb.2.2
    simpa [listRate, Nat.add_assoc] using this
  have hlog := field_width_core r32 hmE hp fb.1.ne_zero hlarge
  have hsq : (stageRate A C 0 φ)^2 ≤ (stageRate A C 0 φ)^(C/2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

end General.Compressed

