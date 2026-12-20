import MinMax
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction

/-! A single reduction works for the entire promise. The output order
also dominates the input encoding length, independently of the promise side. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def minmaxGap (D : ℝ) : PromiseProblem Padded where
  yes := {x | vertexOpt x.2 = 1 ∧ ∃ k, Sparse x.2 k}
  no := {x | 1 < vertexOpt x.2 ∧ Sparse x.2 (vertexOpt x.2) ∧
    targetRate (paddedOrder x.1 x.2) ≤ D * vertexOpt x.2}
  disjoint := Set.disjoint_left.mpr fun _ hy hn => hn.1.ne hy.1.symm

theorem minmax_reduction :
    ∃ D : ℝ, 0 < D ∧ ∃ f : CNF ℕ → Padded, ComputableInPolyTime f encCNF encoding ∧
      (∀ φ, (encCNF φ).length ≤ paddedOrder (f φ).1 (f φ).2) ∧
      Set.MapsTo f ThreeSAT (minmaxGap D).yes ∧
      Set.MapsTo f ThreeSATᶜ (minmaxGap D).no := by
  obtain ⟨A,C,⟨S⟩⟩ := ClauseField.BlockPlan.singleCopy
  obtain ⟨d,bound⟩ := S.edge_bound
  let B := S.base bound
  let R := B.repeat B.smallValue
  let U := R.source
  let f (φ : CNF ℕ) : Padded := (U.N φ,runGraph (U.N φ) (U.game φ))
  let D := Real.sqrt (4 * ((2*(d * sourceRounds C)+80 : ℕ) : ℝ))
  have width : ComputableInPolyTime U.dim encCNF encUnary :=
    unary_mul' (const (sourceRounds C)) (bitBudget_poly A C)
  have size : ComputableInPolyTime B.N encCNF encUnary := paddedSize_poly A C
  have time : ComputableInPolyTime f encCNF encoding :=
    uniform_graph U.game size width (B.product_poly B.smallValue size (bitBudget_poly A C)
      (S.base_time bound)) U.pos U.dim_le
  have gap (φ) := run_gap (R.four φ) (U.dim_le φ) (U.game φ) (U.edges φ)
  refine ⟨D,by unfold D; positivity,f,time,fun φ =>
    (paddedSize_length A C φ).trans (gap φ).1,?_,?_⟩
  · intro φ hφ
    obtain ⟨_,_,sp,yes,_,_⟩ := gap φ
    exact ⟨(exact_iff_vertexOpt _ _).mp (yes (U.yes φ hφ)),_,sp⟩
  · intro φ hφ
    obtain ⟨_,_,sp,_,no,rate⟩ := gap φ
    have e : vertexOpt (f φ).2 = scale (U.N φ)+1 :=
      (exact_iff_vertexOpt _ _).mp (no (U.no φ hφ))
    change 1 < vertexOpt (f φ).2 ∧ Sparse (f φ).2 (vertexOpt (f φ).2) ∧
      targetRate (paddedOrder (f φ).1 (f φ).2) ≤ D * vertexOpt (f φ).2
    rw [e]
    exact ⟨Nat.succ_lt_succ (scale_pos (U.pos φ)),sp,rate⟩

theorem minmax_promise_npHard :
    ∃ D : ℝ, 0 < D ∧ PromiseProblem.NPHard encoding (minmaxGap D) := by
  obtain ⟨D,hD,f,time,_,yes,no⟩ := minmax_reduction
  exact ⟨D,hD,(PromiseProblem.npHard_ofSet_iff.mpr ThreeSAT_npHard).trans ⟨f,time,yes,no⟩⟩

end General.Compressed
