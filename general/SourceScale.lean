import Parameters
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.Real.Sqrt

/-! Discrete arithmetic for the quantitative projection game. This file
does not assume or prove a PCP construction or parallel repetition. -/

namespace General.Compressed

/-- The integer part of b^(1/(C+1)), found by bounded search. -/
def sourceG (C b : ℕ) := Nat.findGreatest (fun x => x^(C+1) ≤ b) b

/-- Take a multiple of four so the exponent j/4 is an integer. -/
def sourceRounds (C : ℕ) := 4 * (4*(C+1)+1)

private def minG (A C : ℕ) :=
  A * sourceRounds C + 4^(4*(C+1)+1) * (2^(C+1))^4 + 2

def sourceThreshold (A C : ℕ) := minG A C ^ (C+1)

theorem sourceG_spec (C b : ℕ) :
    sourceG C b ≤ b ∧ sourceG C b ^ (C+1) ≤ b ∧ b < (sourceG C b + 1)^(C+1) := by
  let P (x : ℕ) := x^(C+1) ≤ b
  refine ⟨Nat.findGreatest_le _, Nat.findGreatest_spec (P := P) (Nat.zero_le b)
    (by simp [P]), ?_⟩
  by_contra! h
  have more : sourceG C b + 1 ≤ sourceG C b :=
    Nat.le_findGreatest (P := P) ((Nat.le_self_pow (Nat.succ_ne_zero C) _).trans h) h
  exact (Nat.not_succ_le_self _ more)

private theorem repeated {s b g : ℕ} (hg : 2 ≤ g)
    (big : 4^(4*s+1) * (2^s)^4 < g) (hi : b < (g+1)^s) :
    4^(4*s+1) * b^4 < g^(4*s+1) := by
  have up : b ≤ (2*g)^s := hi.le.trans (Nat.pow_le_pow_left (by omega) s)
  calc
    _ ≤ 4^(4*s+1) * ((2*g)^s)^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left up _)
    _ = (4^(4*s+1) * (2^s)^4) * g^(4*s) := by
      rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul g, Nat.mul_comm s 4, Nat.mul_assoc]
    _ < g * g^(4*s) := Nat.mul_lt_mul_of_pos_right big (Nat.pow_pos (by omega))
    _ = _ := by rw [Nat.pow_succ, Nat.mul_comm]

/-- If the base game needs at most A*g^C bits per label and has value at
most 1/g, these bounds give room for j copies and compare the small-value
repetition estimate with the strict threshold used by the list decoder. -/
theorem source_scale {A C b : ℕ} (hb : sourceThreshold A C ≤ b) :
    let g := sourceG C b
    let j := sourceRounds C
    2 ≤ g ∧ g ≤ b ∧ A*j*g^C ≤ b ∧
      (4 / (g : ℝ))^(j/4) < 1 / ((b : ℝ)*b*(b*b)) := by
  let g := sourceG C b
  have low : minG A C ≤ g := Nat.le_findGreatest (P := fun x => x^(C+1) ≤ b)
    ((Nat.le_self_pow (Nat.succ_ne_zero C) _).trans hb) hb
  unfold minG at low
  obtain ⟨le,fit,hi⟩ := sourceG_spec C b
  change g ≤ b at le
  have hg : 2 ≤ g := by omega
  refine ⟨hg,le,?_,?_⟩
  · have h : A*sourceRounds C ≤ g := by omega
    rw [Nat.pow_succ] at fit
    exact (Nat.mul_le_mul_right (g^C) h).trans ((Nat.mul_comm _ _).le.trans fit)
  · have cross := repeated (s := C+1) hg (by omega) hi
    have gp : 0 < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
    have bp : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
    change (4 / (g : ℝ))^(sourceRounds C/4) < _
    rw [sourceRounds, Nat.mul_div_cancel_left _ (by decide : 0 < 4), div_pow,
      div_lt_div_iff₀ (pow_pos gp _) (mul_pos (mul_pos bp bp) (mul_pos bp bp)), one_mul,
      show (b : ℝ)*b*(b*b) = (b : ℝ)^4 by ring]
    exact_mod_cast cross

/-- An explicit input-length cutoff for the same choice at b = scale N. -/
theorem source_scale_large {A C N : ℕ}
    (hN : 2^(2^(2*(sourceThreshold A C)^2 + 1)) ≤ N) :
    let g := sourceG C (scale N)
    let j := sourceRounds C
    2 ≤ g ∧ g ≤ scale N ∧ A*j*g^C ≤ scale N ∧
      (4 / (g : ℝ))^(j/4) < 1 / ((scale N : ℝ)*scale N*(scale N*scale N)) :=
  source_scale (scale_large _ hN)

end General.Compressed
