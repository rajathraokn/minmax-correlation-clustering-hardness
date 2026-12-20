import ApproxRoot
import SourcePadding

/-! A sufficient source for the growing lower bound. The only machine
requested here is the one producing the single-copy projection tables. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
  Cslib.PCP Cslib.PCP.Encoded

def bitBudget (A C : ℕ) (φ : CNF ℕ) := A * denominator A C φ ^ C

structure SingleCopy (A C : ℕ) where
  game : ∀ φ, Instance (bitBudget A C φ)
  time : ComputableInPolyTime (fun φ => (game φ).edges.map arcData) encCNF (encList encArcData)
  yes : ∀ φ, φ ∈ ThreeSAT → ((game φ).toGraph projectionEval).Satisfiable
  no : ∀ φ, φ ∉ ThreeSAT →
    1 - ((game φ).toGraph projectionEval).unsatVal ≤ 1 / (denominator A C φ : ℝ)

variable {A C d : ℕ} (S : SingleCopy A C)

/-- The machine's output size supplies an edge bound with a fixed exponent. -/
theorem SingleCopy.edge_bound :
    ∃ d : ℕ, ∀ φ, (S.game φ).edges.length ≤ (paddedSize A C φ)^d := by
  have bound : PolyBounded (fun φ => (encCNF φ).length) (fun φ => (S.game φ).edges.length) := by
    simpa using (length_list' S.time).polyBounded_length
  obtain ⟨c,k,h⟩ := bound.exists_le
  refine ⟨c+k,fun φ => (h φ).trans ?_⟩
  rw [Nat.pow_add]
  have four := cutoffN_four A C
  have lo : 2 ≤ paddedSize A C φ := (by decide : 2 ≤ 4).trans (four.trans (paddedSize_large A C φ))
  exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n := c)).le.trans (Nat.pow_le_pow_left lo c))
    (Nat.pow_le_pow_left (by unfold paddedSize; omega) k)

private def identityCode (m : ℕ) : Code (Cube m) m := ⟨id,id,fun _ => rfl⟩

def SingleCopy.base (bound : ∀ φ, (S.game φ).edges.length ≤ (paddedSize A C φ)^d) :
    BaseGames A C d where
  N := paddedSize A C
  dim := bitBudget A C
  left φ := Cube (bitBudget A C φ)
  right φ := Cube (bitBudget A C φ)
  dec _ := inferInstance
  L _ := identityCode _
  R _ := identityCode _
  game := S.game
  large := paddedSize_large A C
  bits _ := le_rfl
  edges := bound
  yes := S.yes
  no := S.no

theorem SingleCopy.base_time (bound : ∀ φ, (S.game φ).edges.length ≤ (paddedSize A C φ)^d) :
    let B := S.base bound
    ComputableInPolyTime (fun φ => (padGame (B.L φ) (B.R φ) (B.game φ)).edges.map arcData)
      encCNF (encList encArcData) := by
  have eq {m : ℕ} (G : Instance m) : padGame (identityCode m) (identityCode m) G = G := by
    cases G
    simp [padGame,identityCode]
  dsimp only [base]
  simp_rw [eq]
  exact S.time

/-- The gap constant may depend on the fixed machine producing the source. -/
theorem SingleCopy.hardness (S : SingleCopy A C) :
    ∃ D : ℝ, 0 < D ∧ ∀ L : Set Padded, (∀ x, Low x → x ∈ L) →
      (∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
        targetRate (paddedOrder x.1 x.2) ≤ D * k → x ∉ L) → NPHard encoding L := by
  obtain ⟨d,bound⟩ := S.edge_bound
  refine ⟨Real.sqrt (4 * ((2*(d * sourceRounds C)+80 : ℕ) : ℝ)), by positivity, ?_⟩
  exact base_hardness (S.base bound) (paddedSize_poly A C) (bitBudget_poly A C)
    (S.base_time bound)

theorem SingleCopy.approx_implies_P_eq_NP (S : SingleCopy A C)
    (value : Padded → ℕ) (poly : ComputableInPolyTime value encoding encNat)
    (r : ℕ → ℝ) (little : Asymptotics.IsLittleO Filter.atTop r targetRate)
    (n₀ : ℕ) (estimate : ∀ x : Padded, n₀ ≤ paddedOrder x.1 x.2 →
      ∀ k, Sparse x.2 k → ∀ j, Exact x.2 j →
        j ≤ value x ∧ (value x : ℝ) ≤ r (paddedOrder x.1 x.2) * j)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  obtain ⟨d,bound⟩ := S.edge_bound
  exact growing_approx_implies_P_eq_NP (S.base bound) (paddedSize_poly A C)
    (paddedSize_length A C) (bitBudget_poly A C) (S.base_time bound)
    value poly r little n₀ estimate enc

end General.Compressed
