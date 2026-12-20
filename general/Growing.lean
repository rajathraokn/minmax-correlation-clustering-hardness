import Output
import Arithmetic

/-! The quantitative, combinatorial reduction. All bounds below use the
same source length N. The source gap and machine running time are separate. -/
namespace General.Compressed

open Cslib.Complexity

def RootGap (D n k : ℕ) :=
  1 < k ∧ Nat.log 2 n ≤ D*k^2*(Nat.log 2 (Nat.log 2 n)+1)

def SoundAt (b : ℕ) {m : ℕ} (G : Instance m) :=
  1 - (G.toGraph projectionEval).unsatVal < 1 / ((b : ℝ) * b * (b * b))

variable {N m d : ℕ}

structure Ready (N : ℕ) (G : Instance m)
    (T : Finset (Probe (Cube m) (scale N))) : Prop where
  small : T.card ≤ total (scale N) m G.edges.length
  legal : ∀ t ∈ T, Legal t
  covers : Covers G T

theorem exists_ready (G : Instance m) (hN : 2 ≤ N) (hm : m ≤ scale N) :
    ∃ T, Ready N G T := by
  obtain ⟨T,sz,leg,cov⟩ := system G (scale_pos hN) hm
  exact ⟨T,sz,leg,cov⟩

/-- The gap estimate is in the actual padded output order. The graph
contains one negative star, and has degeneracy at most two. -/
theorem growing {G : Instance m} (hN : 2 ≤ N) (hm : m ≤ scale N)
    (edges : G.edges.length ≤ N^d)
    {T : Finset (Probe (Cube m) (scale N))} (good : Ready N G T) (c : Names m) :
    let H := build c G T
    let n := paddedOrder N H
    N ≤ n ∧ n ≤ N^(2*d+80) ∧ Sparse H (scale N+1) ∧
    RootGap (2*d+80) n (scale N+1) ∧
    ((G.toGraph projectionEval).Satisfiable → Exact H 1) ∧
    (SoundAt (scale N) G → Exact H (scale N+1)) := by
  let H := build c G T
  have lo : N ≤ paddedOrder N H := Nat.le_add_right _ _
  have hi : paddedOrder N H ≤ N^(2*d+80) := by
    refine (Nat.add_le_add_left ((support_bound H).trans
      (Nat.mul_le_mul_left 2 (record_bound hN hm c G T good.small))) _).trans ?_
    exact order_bound hN hm edges
  obtain ⟨sp,y,n⟩ := exact_gap c (scale_pos hN) good.legal good.covers
  exact ⟨lo,hi,sp,⟨Nat.succ_lt_succ (scale_pos hN),scale_gap lo hi⟩,y,n⟩

/-- A single test set works for both promise cases, independently of
whether the source is satisfiable. -/
theorem compressed_reduction (G : Instance m) (hN : 2 ≤ N) (hm : m ≤ scale N)
    (edges : G.edges.length ≤ N^d) :
    ∃ T : Finset (Probe (Cube m) (scale N)), ∀ c : Names m,
      let H := build c G T
      let n := paddedOrder N H
      N ≤ n ∧ n ≤ N^(2*d+80) ∧ Sparse H (scale N+1) ∧
      RootGap (2*d+80) n (scale N+1) ∧
      ((G.toGraph projectionEval).Satisfiable → Exact H 1) ∧
      (SoundAt (scale N) G → Exact H (scale N+1)) := by
  obtain ⟨T,hT⟩ := exists_ready G hN hm
  exact ⟨T,growing hN hm edges hT⟩

end General.Compressed
