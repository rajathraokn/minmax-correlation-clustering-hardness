import FrontEnd
import SourceScale

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

variable {N m d : ℕ}

/-- The actual ordered edge list enjoys the analytic gap. Neither a source
hypothesis nor an algorithmic hypothesis is needed for this implication. -/
theorem run_gap (hN : 4 ≤ N) (hm : m ≤ scale N)
    (G : Instance m) (edges : G.edges.length ≤ N^d) :
    let H := runGraph N G
    let n := paddedOrder N H
    N ≤ n ∧ n ≤ N^(2*d+80) ∧ Sparse H (scale N+1) ∧
    ((G.toGraph projectionEval).Satisfiable → Exact H 1) ∧
    (SoundAt (scale N) G → Exact H (scale N+1)) ∧
    Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
      Real.sqrt (4 * ((2*d+80 : ℕ) : ℝ)) * ((scale N+1 : ℕ) : ℝ) := by
  have pos : 2 ≤ N := by omega
  let T := runTables (scale N) G
  have eq := generated_same G T
  obtain ⟨lo,hi,sp,gap,yes,no⟩ := growing pos hm edges (run_ready pos hm G) (number G T)
  dsimp only [runGraph]
  rw [eq.order,eq.sparse,eq.cost,eq.cost]
  exact ⟨lo,hi,sp,yes,no,real_gap (hN.trans lo) gap⟩

/-- Only the proof of correctness needs names for words absent from the packet. -/
noncomputable def concretePlan (S : Source d) : Plan S where
  tests φ := runTables (scale (S.N φ)) (S.game φ)
  valid φ := run_ready (S.pos φ) (S.dim_le φ) (S.game φ)
  names φ := number (S.game φ) (runTables (scale (S.N φ)) (S.game φ))

theorem run_time (S : Source d)
    (front : ComputableInPolyTime (fun φ => (S.N φ,makePacket (S.N φ) (S.game φ)))
      encCNF (encProd encUnary encPacket)) :
    ComputableInPolyTime (fun φ => (S.N φ,runGraph (S.N φ) (S.game φ))) encCNF encoding := by
  have eq (φ : CNF ℕ) : runGraph (S.N φ) (S.game φ) =
      back (makePacket (S.N φ) (S.game φ)) := (back_correct _ _).symm
  simp_rw [eq]
  exact front.fst'.prod (back_poly.comp front.snd')

/-- Time for the front end includes computing the quantitative source and
the explicit variable-length packet. All later stages are certified. -/
theorem front_hardness (S : Source d) (large : ∀ φ, 4 ≤ S.N φ)
    (front : ComputableInPolyTime (fun φ => (S.N φ,makePacket (S.N φ) (S.game φ)))
      encCNF (encProd encUnary encPacket))
    (L : Set Padded) (good : ∀ x, Low x → x ∈ L)
    (bad : ∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
      let n := paddedOrder x.1 x.2
      Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
        Real.sqrt (4 * ((2*d+80 : ℕ) : ℝ)) * k → x ∉ L) :
    NPHard encoding L :=
  implementation_hardness S (concretePlan S) large (fun φ => runGraph (S.N φ) (S.game φ))
    (fun _ => generated_same _ _) (run_time S front) L good bad

end General.Compressed
