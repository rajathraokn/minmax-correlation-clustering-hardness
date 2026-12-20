import MainRoot

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-- An implementation can enumerate tests in any order, and can remove
duplicate records. In particular it need not compute Finset.toList. -/
def Same (H K : Signed) := ∀ e, e ∈ H ↔ e ∈ K

theorem Same.adj {H K : Signed} (h : Same H K) : Adj H = Adj K := by
  funext u v s
  exact propext (or_congr (h _) (h _))

theorem Same.sparse {H K : Signed} (h : Same H K) (k : ℕ) :
    Sparse H k ↔ Sparse K k := by
  unfold Sparse Simple TwoDegenerate NegativeStar
  rw [h.adj]

theorem Same.cost {H K : Signed} (h : Same H K) (k : ℕ) :
    Exact H k ↔ Exact K k := by
  unfold Exact Cost Bad
  rw [h.adj]

theorem Same.order {H K : Signed} (h : Same H K) (N : ℕ) :
    paddedOrder N H = paddedOrder N K := by
  have eq : support H = support K := by
    ext x
    simp only [support,Finset.mem_union,List.mem_toFinset,List.mem_map,h _]
  rw [paddedOrder,paddedOrder,eq]

theorem implementation_hardness {d : ℕ} (S : Source d) (P : Plan S)
    (large : ∀ φ, 4 ≤ S.N φ)
    (run : CNF ℕ → Signed)
    (records : ∀ φ, Same (run φ) (emitGraph S P φ).2)
    (time : ComputableInPolyTime (fun φ => (S.N φ,run φ)) encCNF encoding)
    (L : Set Padded) (good : ∀ x, Low x → x ∈ L)
    (bad : ∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
      let n := paddedOrder x.1 x.2
      Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
        Real.sqrt (4 * ((2*d+80 : ℕ) : ℝ)) * k → x ∉ L) :
    NPHard encoding L := by
  refine ThreeSAT_npHard.trans ⟨fun φ => (S.N φ,run φ),time,?_⟩
  intro φ
  obtain ⟨lo,_,sp,rate,yes,no⟩ := growing (S.pos φ) (S.dim_le φ) (S.edges φ)
    (P.valid φ) (P.names φ)
  let k := scale (S.N φ)+1
  have ss : Sparse (run φ) k := ((records φ).sparse k).mpr sp
  constructor
  · intro h
    exact good (S.N φ,run φ) ⟨((records φ).cost 1).mpr (yes (S.yes φ h)),k,ss⟩
  · intro mem
    by_contra hn
    apply bad (S.N φ,run φ) k rate.1 ss (((records φ).cost k).mpr (no (S.no φ hn))) _ mem
    dsimp only
    rw [(records φ).order]
    exact real_gap ((large φ).trans lo) rate

end General.Compressed
