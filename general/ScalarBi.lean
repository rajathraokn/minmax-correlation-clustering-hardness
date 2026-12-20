import PlaneSize

namespace General.Compressed.ClauseField
open LineTest

/-- Only the two-dimensional assertion for prime fields remains.
The exponent c is fixed before choosing the outer verifier parameters. -/
def PrimeBiTest (c : ℕ) : Prop :=
  ∀ (L d q : ℕ) [Fact (Nat.Prime q)], 2 ≤ L → d ≤ L^10 → L^c ≤ q →
    let ε := 1 / (20*(L : ℝ))
    BiTest (ZMod q) d (ε^8/2) ε (rowBudget d ε / 3)

theorem rows_of_prime {c a N : ℕ} (h : 4 ≤ N) (ha : 128+c ≤ a) (test : PrimeBiTest c) :
    ScalarRows a N := by
  let k := 5+a*2
  have hl := side_large h
  have pos : 0 < side N := by omega
  have hd := (degree_bounds _ _ hl (dim_small N)).1
  have hq := (Nat.le_add_left _ _).trans (scalar_bounds k h).2.1
  have lower (e : ℕ) (he : e ≤ 16+k) : side N ^ e ≤ scalarPrime k N :=
    (Nat.pow_le_pow_right pos he).trans hq
  refine rows_of_bivariate ?_ (test _ _ _ hl hd (lower c (by unfold k; omega)))
  rw [ZMod.card]
  exact plane_room hl hd (lower 268 (by unfold k; omega))

theorem line_of_prime {c a N : ℕ} (h : 4 ≤ N) (ha : 128+c ≤ a) (test : PrimeBiTest c) :
    LineHyp a N := by
  have big : 48 ≤ a := by omega
  exact line_of_repair h big (repair_of_planes h
    (planar_of_scalar_rows h big (rows_of_prime h ha test)))

noncomputable def primeOuter {c : ℕ} (A C : ℕ) (test : PrimeBiTest c) :=
  uniformOuter (128+c) A C fun φ => line_of_prime (padded_four A C φ) le_rfl test

end General.Compressed.ClauseField
