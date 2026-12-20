import PlaneTail

/-! Average over consecutive parameters z,z+1 on a random line.
This samples two independent points for every z. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

omit [DecidableEq F] in
theorem pair_average (E : F × F → F × F → ℝ) :
    (Fintype.card F : ℝ) * (∑ a, ∑ b, E a b) =
    ∑ p : (F × F) × (F × F), ∑ z : F, E (p.1+z • p.2) (p.1+(z+1) • p.2) := by
  conv_rhs => rw [sum_comm]
  have e (z : F) : (∑ p : (F × F) × (F × F), E (p.1+z • p.2) (p.1+(z+1) • p.2)) =
      ∑ a, ∑ b, E a b := by
    exact (Equiv.sum_comp (pairEval z (z+1) (by simp))
      (fun p : (F × F) × (F × F) => E p.1 p.2)).trans (Fintype.sum_prod_type _)
  simp_rw [e,sum_const,card_univ,nsmul_eq_mul]

theorem pair_loss (E : F × F → F × F → ℝ) (one : ∀ a b, E a b ≤ 1)
    (B : Finset ((F × F) × (F × F))) {β : ℝ} (hb : 0 ≤ β)
    (small : (B.card : ℝ) ≤ β * (Fintype.card F : ℝ)^4)
    (good : ∀ p ∉ B, (∑ z : F, E (p.1+z • p.2) (p.1+(z+1) • p.2)) ≤ β*Fintype.card F) :
    (∑ a, ∑ b, E a b) ≤ 2*β*(Fintype.card F : ℝ)^4 := by
  let q := (Fintype.card F : ℝ)
  have pq : 0 < q := by unfold q; positivity
  have per (p : (F × F) × (F × F)) :
      (∑ z : F, E (p.1+z • p.2) (p.1+(z+1) • p.2)) ≤ β*q + if p ∈ B then q else 0 := by
    split
    · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,q] using
        sum_le_sum (s := univ) (fun z : F => fun _ => one (p.1+z • p.2) (p.1+(z+1) • p.2))
    next h => simpa only [add_zero] using good p h
  apply le_of_mul_le_mul_left _ pq
  rw [show q = (Fintype.card F : ℝ) from rfl,pair_average]
  refine (sum_le_sum (s := univ) (fun p _ => per p)).trans ?_
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    Fintype.card_prod,Nat.cast_mul,nsmul_eq_mul,q]
  linarith only [mul_le_mul_of_nonneg_right small pq.le]

end General.Compressed.LineTest
