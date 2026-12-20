import TransferRoot
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Real.Sqrt

namespace General.Compressed

/-- Conversion from the integer certificate to the analytic gap in the
draft. Base two keeps the rounding constants elementary. -/
theorem real_gap {D n k : ℕ} (hn : 4 ≤ n) (h : RootGap D n k) :
    Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
      Real.sqrt (4 * (D : ℝ)) * k := by
  let L := Nat.log 2 n
  let M := Nat.log 2 L
  let x := Real.logb 2 n
  let y := Real.logb 2 x
  have large : 2 ≤ L := Nat.le_log_of_pow_le (by decide) hn
  have pos : 1 ≤ M := Nat.le_log_of_pow_le (by decide) large
  have xl : (L : ℝ) ≤ x := by simpa [L,x] using Real.natLog_le_logb n 2
  have upper : x < (L : ℝ)+1 := by
    have fl : ⌊x⌋₊ = L := by simpa [x,L] using Real.natFloor_logb_natCast 2 n
    rw [← fl]
    exact Nat.lt_floor_add_one x
  have lpos : (2 : ℝ) ≤ L := by exact_mod_cast large
  have ym : (M : ℝ) ≤ y := by
    apply le_trans (b := Real.logb 2 L)
    · simpa [M] using Real.natLog_le_logb L 2
    exact Real.logb_le_logb_of_le (by norm_num) (by linarith) xl
  have mpos : (1 : ℝ) ≤ M := by exact_mod_cast pos
  have bound : (L : ℝ) ≤ D*(k : ℝ)^2*((M : ℝ)+1) := by
    exact_mod_cast (show L ≤ D*k^2*(M+1) from h.2)
  have by2 : (M : ℝ)+1 ≤ 2*y := by linarith
  have goal : x / y ≤ (4*(D : ℝ)) * k^2 := by
    apply (div_le_iff₀ (by linarith : 0 < y)).mpr
    calc
      x ≤ 2*L := by linarith
      _ ≤ 2*(D*(k : ℝ)^2*((M : ℝ)+1)) := by gcongr
      _ ≤ 2*(D*(k : ℝ)^2*(2*y)) := by gcongr
      _ = _ := by ring
  have := Real.sqrt_le_sqrt goal
  rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
  exact this

end General.Compressed
