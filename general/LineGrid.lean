import LineAgreement

/-! Interpolate only a single column. A disagreement at a prescribed
node bounds the number of generic slices with identical restrictions.
Within any other slice the usual univariate root bound applies. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F S : Type} [Field F] [DecidableEq F] [Fintype S]

theorem root_count (r : S → F) (hr : Function.Injective r) (P : F[X]) (hp : P ≠ 0)
    (agree : S → Prop) [DecidablePred agree] (h : ∀ s, agree s → P.eval (r s) = 0) :
    (univ.filter agree).card ≤ P.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le P.roots).trans (card_roots' P))
  refine card_le_card_of_injOn r ?_ hr.injOn
  intro s hs
  rw [mem_coe,Multiset.mem_toFinset,mem_roots hp,IsRoot.def]
  exact h s (mem_filter.mp hs).2

def GridDiff (r : S → F) (d D : ℕ) (u v : S → F → F) : Prop :=
  (∀ s, ∃ P : F[X], P.natDegree ≤ d ∧ ∀ z, P.eval z = u s z - v s z) ∧
  ∃ (z : F) (Q : F[X]), Q ≠ 0 ∧ Q.natDegree ≤ D ∧
    ∀ s, Q.eval (r s) = u s z - v s z

variable [Fintype F]

omit [Field F] in
theorem hit_sum (u v : F → F) : (∑ z, hit (u z) (v z)) ≤ (Fintype.card F : ℝ) := by
  simpa using sum_le_sum (s := univ) (fun z _ => show hit (u z) (v z) ≤ 1 by
    unfold hit; split <;> simp)

theorem grid_bound {r : S → F} (hr : Function.Injective r) {d D : ℕ} {u v : S → F → F}
    (h : GridDiff r d D u v) :
    ∑ s, ∑ z, hit (u s z) (v s z) ≤
      (Fintype.card S : ℝ)*d + (D : ℝ)*Fintype.card F := by
  obtain ⟨rows,z,Q,hQ,hD,col⟩ := h
  have count := (root_count r hr Q hQ (fun s => u s z = v s z)
    (fun s he => by rw [col,he,sub_self])).trans hD
  have line (s : S) : (∑ t, hit (u s t) (v s t)) ≤
      (d : ℝ) + (if u s z = v s z then (Fintype.card F : ℝ) else 0) := by
    split
    · exact (hit_sum _ _).trans (le_add_of_nonneg_left (by positivity))
    next ne =>
      obtain ⟨P,hp,eq⟩ := rows s
      have nz : P ≠ 0 := by
        intro he
        apply ne
        rw [← sub_eq_zero,← eq,he,eval_zero]
      have hc := (root_count id Function.injective_id P nz (fun t => u s t = v s t)
        (fun t ht => by rw [id,eq,ht,sub_self])).trans hp
      simp only [hit, ← sum_filter,sum_const,nsmul_eq_mul,mul_one,add_zero]
      exact_mod_cast hc
  refine (sum_le_sum (fun s _ => line s)).trans ?_
  rw [sum_add_distrib, ← sum_filter]
  simp only [sum_const,nsmul_eq_mul,card_univ]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity))

end General.Compressed.LineTest
