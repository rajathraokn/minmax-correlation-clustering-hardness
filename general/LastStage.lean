import Inner
import StageFit

/-! Sufficient hypotheses for the last cube-root step. The intermediate
test may be wider than the final budget. Its accepting views need never
be enumerated by the compiler. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure StageOuter (A C i : ℕ) where
  m : CNF ℕ → ℕ
  test : ∀ φ, ViewTest (m φ)
  ok : CNF ℕ → ℕ → Point → Bool
  dim : ComputableInPolyTime m encCNF encUnary
  tapes : ComputableInPolyTime (fun φ => (test φ).tapes) encCNF encUnary
  slots : ComputableInPolyTime (fun φ => (test φ).slots) encCNF encUnary
  query : ComputableInPolyTime (fun z : CNF ℕ × Pos => (test z.1).atPos z.2)
    (encProd encCNF encPos) encUnary
  positive : ∀ φ, 0 < (test φ).tapes ∧ 0 < (test φ).slots
  yes : ∀ φ, φ ∈ ThreeSAT → (test φ).HasProof (ok φ)
  no : ∀ φ, φ ∉ ThreeSAT → (test φ).SoundOnViews (ok φ) (1 / (stageRate A C i φ : ℝ))

namespace StageOuter
noncomputable section

variable {A C i : ℕ}

def wiring (V : StageOuter A C i) :=
  regularWiring V.test V.tapes V.slots V.query (stageRate_poly A C i)

variable (V : StageOuter A C 1) (I : ∀ φ, Inner (V.m φ) (bitBudget A C φ))

/-- The decoder works on the regularized test. Its successful blocks and
symbols are short, and its list covers all but 1/(4r) agreement. -/
def finish (ha : 16^C ≤ A) (hc : 8 * degreeExponent + 2 ≤ C)
    (M : InnerMachine I) (pos : ∀ φ, 0 < (I φ).coins ∧ 0 < (I φ).reads)
    (size : ∀ φ, (I φ).symbol ≤ stageRate A C 0 φ ^ (C/2) ∧
                  (I φ).width ≤ stageRate A C 0 φ ^ (C/2))
    (short : ∀ φ z r x a, (I φ).decode z r x = some a →
      Short (I φ).symbol a ∧ Short (I φ).width x)
    (enc : ∀ φ, φ ∈ ThreeSAT → (V.wiring.install I φ).Encodes (V.wiring.test φ) (V.ok φ))
    (list : ∀ φ, φ ∉ ThreeSAT → (V.wiring.install I φ).RowSound (V.wiring.test φ)
      (V.ok φ) (8*stageRate A C 0 φ) (1 / (4*(stageRate A C 0 φ : ℝ)))) :
    LocalVerifier A C := by
  let R := V.wiring.compose I M V.dim V.tapes V.slots V.positive pos
    (fun φ => final_fit φ ha hc (size φ).1 (size φ).2) short V.yes enc V.no list
  refine { R with no := ?_ }
  intro φ h p v hv
  refine (R.no φ h p v hv).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have g : 2 ≤ denominator A C φ := (source_scale_large (paddedSize_large A C φ)).1
  have E := stage_sound (stageRate_large A C 0 φ)
    (δ := 1 / (4*(stageRate A C 0 φ : ℝ))) le_rfl le_rfl le_rfl
  rw [← stageRate_succ] at E
  refine (le_add_of_nonneg_right (by positivity)).trans (E.trans ?_)
  apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
  apply Nat.cast_le.mpr
  simp only [stageRate,pow_zero,pow_one]
  omega

end
end StageOuter
end General.Compressed
