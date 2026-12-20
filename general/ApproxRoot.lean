import Uniform
import Mathlib.Data.Set.Finite.List
import CslibFrontier.Computability.Complexity.Classes.P.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

noncomputable def targetRate (n : ℕ) :=
  Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n))

private theorem eventual_gap {r : ℕ → ℝ} (little : Asymptotics.IsLittleO Filter.atTop r targetRate)
    (D : ℝ) (hd : 0 ≤ D) :
    ∃ B, ∀ n : ℕ, B ≤ n → ∀ k : ℕ, 0 < k → targetRate n ≤ D * k → r n < k := by
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.mp (little.def
    (by positivity : 0 < (D+1)⁻¹))
  refine ⟨B,fun n hn k hk gap => ?_⟩
  have h := hB n hn
  have pos : 0 ≤ targetRate n := Real.sqrt_nonneg _
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg pos] at h
  refine lt_of_le_of_lt ((le_abs_self _).trans h) ?_
  rw [inv_mul_lt_iff₀ (by positivity : 0 < D+1)]
  have : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  linarith

variable {d A C : ℕ}

/-- Assume a uniform single-copy source with padding. The finite prefix
is handled by a finite lookup, so the approximation bound need only hold
eventually. The estimator returns a binary natural number. -/
theorem growing_approx_implies_P_eq_NP (S : BaseGames A C d)
    (size : ComputableInPolyTime S.N encCNF encUnary)
    (padding : ∀ φ, (encCNF φ).length ≤ S.N φ)
    (dim : ComputableInPolyTime S.dim encCNF encUnary)
    (arcs : ComputableInPolyTime (fun φ =>
      (padGame (S.L φ) (S.R φ) (S.game φ)).edges.map arcData) encCNF (encList encArcData))
    (value : Padded → ℕ) (poly : ComputableInPolyTime value encoding encNat)
    (r : ℕ → ℝ) (little : Asymptotics.IsLittleO Filter.atTop r targetRate)
    (n₀ : ℕ) (estimate : ∀ x : Padded, n₀ ≤ paddedOrder x.1 x.2 →
      ∀ k, Sparse x.2 k → ∀ j, Exact x.2 j →
        j ≤ value x ∧ (value x : ℝ) ≤ r (paddedOrder x.1 x.2) * j)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let R := S.repeat S.smallValue
  let U := R.source
  let F (φ : CNF ℕ) : Padded := (U.N φ,runGraph (U.N φ) (U.game φ))
  have width : ComputableInPolyTime U.dim encCNF encUnary :=
    unary_mul' (const (sourceRounds C)) dim
  have run : ComputableInPolyTime F encCNF encoding :=
    uniform_graph U.game size width (S.product_poly S.smallValue size dim arcs) U.pos U.dim_le
  let D := Real.sqrt (4 * ((2*(d * sourceRounds C)+80 : ℕ) : ℝ))
  obtain ⟨B,cut⟩ := eventual_gap little D (Real.sqrt_nonneg _)
  let L := max B n₀
  let short := {φ : CNF ℕ | S.N φ < L ∧ φ ∈ ThreeSAT}
  have fin : short.Finite :=
    ((List.finite_length_lt Bool L).preimage_embedding encCNF).subset
      (fun φ h => lt_of_le_of_lt (padding φ) h.1)
  obtain ⟨lookup,ht,good⟩ := mem_P.mp (fin.mem_P (enc := encCNF))
  have check := binary_lt' (poly.comp run)
    (unary_to_binary.comp (unary_add' (unary_scale.comp size) (const 1)))
  have dec : ThreeSAT ∈ P encCNF := by
    refine mem_P.mpr ⟨_,ComputableInPolyTime.ite (unary_le' (const L) size) check ht,?_⟩
    intro φ
    by_cases h : L ≤ S.N φ
    · simp only [decide_eq_true h,↓reduceIte,decide_eq_true_eq]
      obtain ⟨lo,_,sp,yes,no,rate⟩ := run_gap (R.four φ) (U.dim_le φ) (U.game φ) (U.edges φ)
      have n : L ≤ paddedOrder (F φ).1 (F φ).2 := h.trans lo
      have est := estimate (F φ) ((le_max_right B n₀).trans n) _ sp
      constructor
      · intro hφ
        have upper := (est 1 (yes (U.yes φ hφ))).2
        rw [Nat.cast_one,mul_one] at upper
        exact Nat.cast_lt.mp (upper.trans_lt (cut _ ((le_max_left B n₀).trans n)
          _ (Nat.succ_pos _) rate))
      · intro low
        by_contra hφ
        exact Nat.not_lt_of_le (est _ (no (U.no φ hφ))).1 low
    · simp only [decide_eq_true_eq,h,↓reduceIte,← good]
      exact ⟨fun hφ => ⟨Nat.lt_of_not_ge h,hφ⟩,fun hφ => hφ.2⟩
  exact P_subset_NP.antisymm fun T h => (ThreeSAT_npHard enc T h).mem_P dec

end General.Compressed
