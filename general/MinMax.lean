import GrowingHard
import VertexObjective

/-! A statement in terms of the minimum possible maximum load.
The star size parameter on the YES side need not equal the optimum. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

theorem minmax_hardness :
    ∃ D : ℝ, 0 < D ∧ ∀ L : Set Padded,
      (∀ x : Padded, vertexOpt x.2 = 1 → (∃ k, Sparse x.2 k) → x ∈ L) →
      (∀ x : Padded, 1 < vertexOpt x.2 → Sparse x.2 (vertexOpt x.2) →
        targetRate (paddedOrder x.1 x.2) ≤ D * vertexOpt x.2 → x ∉ L) →
      NPHard encoding L := by
  obtain ⟨D,pos,H⟩ := growing_hardness
  refine ⟨D,pos,fun L yes no => H L (fun x hx =>
    yes x ((exact_iff_vertexOpt _ _).mp hx.1) hx.2) ?_⟩
  intro x k hk sp opt gap
  rw [← (exact_iff_vertexOpt _ _).mp opt] at hk sp gap
  exact no x hk sp gap

theorem minmax_approx_implies_P_eq_NP
    (value : Padded → ℕ) (poly : ComputableInPolyTime value encoding encNat)
    (r : ℕ → ℝ) (little : Asymptotics.IsLittleO Filter.atTop r targetRate)
    (n₀ : ℕ) (estimate : ∀ x : Padded, n₀ ≤ paddedOrder x.1 x.2 →
      (∃ k, Sparse x.2 k) → vertexOpt x.2 ≤ value x ∧
        (value x : ℝ) ≤ r (paddedOrder x.1 x.2) * vertexOpt x.2)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  refine subroot_approx_implies_P_eq_NP value poly r little n₀ ?_ enc
  intro x hx k sp j opt
  rw [← (exact_iff_vertexOpt _ _).mp opt]
  exact estimate x hx ⟨k,sp⟩

end General.Compressed
