import Prepare
import DecoderFilter

/-! The two PCP constructions still required by the single-composition
approach. A short block is required only on the completeness witnesses.
All size and soundness bounds refer to the padded input and decoder sizes. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

structure DecoderData {K d b : ℕ} (P : OnePassPlan K d b) where
  m : CNF ℕ → ℕ
  δ : CNF ℕ → ℝ
  V : OuterTest m δ
  width : ∀ φ, m φ ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K
  error : ∀ φ, δ φ ≤ 1 / (Nat.log 2 (paddedSize P.A P.C φ) : ℝ)
  I : ∀ φ, Inner (m φ) (bitBudget P.A P.C φ)
  machine : InnerMachine I
  pos : ∀ φ, 0 < (I φ).coins ∧ 0 < (I φ).reads
  symbol : ∀ φ, (I φ).symbol = P.bitsNeeded m φ
  block : ∀ φ, (I φ).width ≤ (Nat.log 2 (P.size φ))^b
  L : CNF ℕ → ℕ
  length : ∀ φ, L φ ≤ (Nat.log 2 (P.size φ))^d

structure Ingredients {K d b : ℕ} (P : OnePassPlan K d b) extends DecoderData P where
  enc : ∀ φ, φ ∈ ThreeSAT → ((P.links V).install I φ).EncodesShort
    ((P.links V).test φ) (V.accept φ) (I φ).width
  list : ∀ φ, φ ∉ ThreeSAT → ((P.links V).install I φ).RowSound
    ((P.links V).test φ) (V.accept φ) (L φ) (1 / (Nat.log 2 (P.size φ) : ℝ))

end General.Compressed
