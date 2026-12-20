import PlaneExponent

namespace General.Compressed.ClauseField
open LineTest
set_option exponentiation.threshold 300

/-- Turn coefficients vanishing on the graph into successive derivative
evaluations. This is purely algebraic, with no density thresholds. -/
def GraphJets : Prop :=
  ∀ (q m d : ℕ) [Fact (Nat.Prime q)], m < q → (d+2)*m < q →
    ∀ (h : ZMod q × ZMod q → ZMod q) (c : Box m → ZMod q),
    c ≠ 0 → (∀ p, graphEval h c p = 0) → Nonempty (Jets h d ((d+2)*m))

theorem prime_of_graph (build : GraphJets) : PrimeBiTest 268 := by
  intro L d q inst hl hd hq
  obtain ⟨m,box,ms,b⟩ := box_budget hl hd hq
  let ε := 1 / (20*(L : ℝ))
  let M := (d+2)*m
  have lp : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
  have ep : 0 < ε := by unfold ε; positivity
  have eu : ε ≤ 1/2 := by
    have : (2:ℝ) ≤ L := by exact_mod_cast hl
    unfold ε
    field_simp
    linarith
  have budget : 4*(M:ℝ) ≤ rowBudget d ε / 3 * ε * q := by
    have h : 384*((d:ℝ)+2)^4*(20*(L:ℝ))^4*m ≤ q := by exact_mod_cast b
    unfold M rowBudget noiseBudget ε
    push_cast
    field_simp
    linarith only [h]
  have small : (M : ℝ) < ε*q := by
    have h := (plane_room hl hd hq).upper
    have hp : 0 < ε*q := by have := inst.out.pos; positivity
    have bound := mul_le_mul_of_nonneg_right (show rowBudget d ε / 3 ≤ 1 from h) hp.le
    linarith only [budget,bound,hp]
  have deg : M < q := by
    have u := mul_le_mul_of_nonneg_right eu (Nat.cast_nonneg (α := ℝ) q)
    exact_mod_cast (show (M:ℝ) < q by linarith [Nat.cast_nonneg (α := ℝ) q])
  refine bi_of_jets (M := M) ?_ ?_ ?_ ?_ ?_
  · rw [ZMod.card]
    have h : 40*(L:ℝ) ≤ q := by
      exact_mod_cast (calc 40*L ≤ L^6*L := Nat.mul_le_mul_right _
                            ((by decide : 40 ≤ 2^6).trans (Nat.pow_le_pow_left hl 6))
                           _ ≤ q := by rw [← pow_succ]; exact
                             (Nat.pow_le_pow_right (by omega : 0 < L) (by decide : 7 ≤ 268)).trans hq)
    field_simp
    linarith
  · have h := pow_le_pow_of_le_one ep.le (by linarith : ε ≤ 1) (by decide : 4 ≤ 8)
    have v := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ep.le eu 2) (sq_nonneg ε)
    change 6*(ε^8/2) ≤ ε^2
    linarith only [h,v,sq_nonneg ε]
  · rwa [ZMod.card]
  · rwa [ZMod.card]
  · intro f
    obtain ⟨c,ne,zero⟩ := box_kernel f (m := m) (by rwa [ZMod.card])
    exact build q m d ms deg f c ne zero

end General.Compressed.ClauseField
