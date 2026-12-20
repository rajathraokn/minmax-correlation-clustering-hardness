import BlockInstall

/-! The two public hardness theorems have no source, verifier, gap,
uniformity or circuit hypothesis. The approximation theorem is stated
for natural-valued upper estimates on the sparse subclass. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace ClauseField.BlockPlan
set_option exponentiation.threshold 1700
set_option maxHeartbeats 1300000

noncomputable def decoder (P : BlockPlan) : BlockDecoder P where
  I := inner P
  machine := machine P
  pos := positive P
  symbol _ := rfl
  block φ := (inner_budget P φ).2
  yes φ _ := yes P φ
  no φ _ _ := no P φ

theorem singleCopy : ∃ A C, Nonempty (SingleCopy A C) :=
  BlockDecoder.source fun P => ⟨decoder P⟩

end ClauseField.BlockPlan

/-- NP-hardness of every language separating cost one from the growing gap. -/
theorem growing_hardness :
    ∃ D : ℝ, 0 < D ∧ ∀ L : Set Padded, (∀ x, Low x → x ∈ L) →
      (∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
        targetRate (paddedOrder x.1 x.2) ≤ D * k → x ∉ L) → NPHard encoding L := by
  obtain ⟨_,_,⟨S⟩⟩ := ClauseField.BlockPlan.singleCopy
  exact S.hardness

/-- An asymptotically smaller approximation on these graphs implies P = NP. -/
theorem subroot_approx_implies_P_eq_NP
    (value : Padded → ℕ) (poly : ComputableInPolyTime value encoding encNat)
    (r : ℕ → ℝ) (little : Asymptotics.IsLittleO Filter.atTop r targetRate)
    (n₀ : ℕ) (estimate : ∀ x : Padded, n₀ ≤ paddedOrder x.1 x.2 →
      ∀ k, Sparse x.2 k → ∀ j, Exact x.2 j →
        j ≤ value x ∧ (value x : ℝ) ≤ r (paddedOrder x.1 x.2) * j)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨_,_,⟨S⟩⟩ := ClauseField.BlockPlan.singleCopy
  exact S.approx_implies_P_eq_NP value poly r little n₀ estimate enc

end General.Compressed
