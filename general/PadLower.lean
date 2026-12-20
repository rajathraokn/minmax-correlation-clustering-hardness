import PadMachine
import Mathlib.Analysis.SpecificLimits.Normed

/-! Lower bound on decoder padding: a fixed power of the logarithm of the
padded input size is eventually dominated by `2^(r^a)`, where `r` is the
initial stage rate. Only the arithmetic of the parameters is checked here. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL

/-- Every fixed polynomial is eventually dominated by `2^r`. -/
theorem pow_le_two_pow_eventually (m : ℕ) : ∃ T : ℕ, ∀ r : ℕ, T ≤ r → r^m ≤ 2^r := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt m (by norm_num : (1:ℝ) < 2)
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp
    (h.eventually (eventually_le_nhds (by norm_num : (0:ℝ) < 1)))
  refine ⟨T, fun r hr => ?_⟩
  have h1 := hT r hr
  rw [div_le_one (by positivity)] at h1
  exact_mod_cast h1

/-- The logarithm of the padded size is bounded by a fixed power of the initial rate,
with an exponent depending only on `C`. -/
theorem log_padded_le_rate (A C : ℕ) (φ : CNF ℕ) :
    Nat.log 2 (paddedSize A C φ) ≤ stageRate A C 0 φ ^ (4*(C+1)+1) := by
  rw [stageRate_zero]
  let g := denominator A C φ
  have lo : 2 ≤ g := (source_scale_large (paddedSize_large A C φ)).1
  have hi : scale (paddedSize A C φ) + 1 ≤ (16*g)^(C+1) :=
    (sourceG_spec C _).2.2.trans_le (Nat.pow_le_pow_left (by change g+1 ≤ 16*g; omega) _)
  refine (log_scale_bound _).trans ?_
  rw [pow_succ (16*g), Nat.mul_comm 4 (C+1), pow_mul, Nat.mul_comm 4]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hi _) (by omega)

/-- Pointwise form with a threshold on the rate that is uniform in `A`. -/
theorem pad_covers (C K : ℕ) :
    ∃ T : ℕ, ∀ (A a : ℕ) (φ : CNF ℕ), 1 ≤ a → T ≤ stageRate A C 0 φ →
      (Nat.log 2 (paddedSize A C φ))^K ≤ 2 ^ (stageRate A C 0 φ ^ a) := by
  obtain ⟨T, hT⟩ := pow_le_two_pow_eventually ((4*(C+1)+1)*K)
  refine ⟨T, fun A a φ ha hr => ?_⟩
  let r := stageRate A C 0 φ
  calc (Nat.log 2 (paddedSize A C φ))^K
      ≤ (r ^ (4*(C+1)+1))^K := Nat.pow_le_pow_left (log_padded_le_rate A C φ) K
    _ = r ^ ((4*(C+1)+1)*K) := (pow_mul _ _ _).symm
    _ ≤ 2^r := hT r hr
    _ ≤ 2^(r^a) := Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by omega) r)

/-- The source threshold dominates `A^(C+1)`. -/
theorem pow_le_sourceThreshold (A C : ℕ) : A^(C+1) ≤ sourceThreshold A C := by
  show A^(C+1) ≤ (A * sourceRounds C + 4^(4*(C+1)+1) * (2^(C+1))^4 + 2)^(C+1)
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ sourceRounds C := by unfold sourceRounds; omega
  have : A ≤ A * sourceRounds C := Nat.le_mul_of_pos_right A this
  omega

/-- The padding forces the denominator to be at least `A`. -/
theorem le_denominator (A C : ℕ) (φ : CNF ℕ) : A ≤ denominator A C φ := by
  have hb : sourceThreshold A C ≤ scale (paddedSize A C φ) :=
    scale_large _ (paddedSize_large A C φ)
  have fit : A^(C+1) ≤ scale (paddedSize A C φ) := (pow_le_sourceThreshold A C).trans hb
  exact Nat.le_findGreatest (P := fun x => x^(C+1) ≤ scale (paddedSize A C φ))
    ((Nat.le_self_pow (Nat.succ_ne_zero C) _).trans fit) fit

theorem le_stageRate (A C : ℕ) (φ : CNF ℕ) : A ≤ stageRate A C 0 φ := by
  rw [stageRate_zero]
  have := le_denominator A C φ
  omega

/-- Threshold-free form: for each `C` and `K`, every sufficiently large `A`
makes the bound hold for all formulas and all exponents `a ≥ 1`. -/
theorem pad_covers_large_A (C K : ℕ) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ (a : ℕ) (φ : CNF ℕ), 1 ≤ a →
      (Nat.log 2 (paddedSize A C φ))^K ≤ 2 ^ (stageRate A C 0 φ ^ a) := by
  obtain ⟨T, hT⟩ := pad_covers C K
  exact ⟨T, fun A hA a φ ha => hT A a φ ha (hA.trans (le_stageRate A C φ))⟩

end General.Compressed

