import RealGap
import Numbering

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- This lower bound does not require either a PCP premise or a machine
premise. The source is an arbitrary finite projection game of the given
size. Completeness and soundness are implications on this game. -/
theorem graph_gap {N m d : ℕ} (hN : 4 ≤ N) (hm : m ≤ scale N)
    (G : Instance m) (edges : G.edges.length ≤ N^d) :
    ∃ T : Finset (Probe (Cube m) (scale N)), Ready N G T ∧
      let H := build (index G T) G T
      let n := paddedOrder N H
      N ≤ n ∧ n ≤ N^(2*d+80) ∧ Sparse H (scale N+1) ∧
      ((G.toGraph projectionEval).Satisfiable → Exact H 1) ∧
      (SoundAt (scale N) G → Exact H (scale N+1)) ∧
      Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
        Real.sqrt (4 * ((2*d+80 : ℕ) : ℝ)) * ((scale N+1 : ℕ) : ℝ) := by
  have pos : 2 ≤ N := by omega
  obtain ⟨T,ht⟩ := exists_ready G pos hm
  obtain ⟨lo,hi,sp,gap,yes,no⟩ := growing pos hm edges ht (index G T)
  exact ⟨T,ht,lo,hi,sp,yes,no,real_gap (hN.trans lo) gap⟩

/-- Explicit conditional complexity statement for the analytic gap.
The two inputs to be discharged are Source and time for a choice of Plan. -/
theorem conditional_root_hardness {d : ℕ} (S : Source d) (P : Plan S)
    (large : ∀ φ, 4 ≤ S.N φ)
    (time : ComputableInPolyTime (emitGraph S P) encCNF encoding)
    (L : Set Padded) (good : ∀ x, Low x → x ∈ L)
    (bad : ∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
      let n := paddedOrder x.1 x.2
      Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
        Real.sqrt (4 * ((2*d+80 : ℕ) : ℝ)) * k → x ∉ L) :
    NPHard encoding L := by
  refine ThreeSAT_npHard.trans ⟨emitGraph S P,time,?_⟩
  intro φ
  obtain ⟨lo,_,sp,rate,yes,no⟩ := growing (S.pos φ) (S.dim_le φ) (S.edges φ)
    (P.valid φ) (P.names φ)
  constructor
  · intro h
    exact good (emitGraph S P φ) ⟨yes (S.yes φ h),scale (S.N φ)+1,sp⟩
  · intro mem
    by_contra hn
    exact bad (emitGraph S P φ) (scale (S.N φ)+1) rate.1 sp (no (S.no φ hn))
      (real_gap ((large φ).trans lo) rate) mem

end General.Compressed
