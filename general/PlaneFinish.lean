import PlaneOracle

/-! No assumption about the number of ambient anchors on a given
plane. Split the error into unexplained points, fragile segments and
ambiguous parameters, each with budget β. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

theorem rows_of_bivariate {t ε : ℝ} (room : LineRoom d (Fintype.card F) t (rowBudget d ε / 3))
    (test : BiTest F d t ε (rowBudget d ε / 3)) : PlaneRows F n d t ε := by
  intro f v p hv hp w
  let β := rowBudget d ε / 3
  let q := (Fintype.card F : ℝ)
  let h := f ∘ onPlane w
  let W := directionWeight v (kept f v p d t ε)
  let S := anchors f v p d t ε
  obtain ⟨P,hP,transfer⟩ := pull_table f v p hv hp t ε w
  let bad (a : F × F) := ε * q ≤ votes ε h P a ∧ ¬ explained d t h a
  have count : ((univ.filter bad).card : ℝ) ≤ β*q^2 := test h P hP
  choose g deg spec using select_explanation d t h
  let Q := fun a u s => g a (s,u)
  let E := fun a b => miss (correct d t f v (onPlane w a) (onPlane w b)) (g a b)
  refine ⟨Q,fun a u => (deg a).row u,?_⟩
  have per (a) : (if w.2 ∈ poor W ε (onPlane w a) then 0 else
        localLoss S (correct d t f v) (fun _ => Q) w a) ≤
      (if bad a then q^2 else 0) + (∑ b, if explained d t h a then E a b else 0) := by
    have nonneg : 0 ≤ (∑ b, if explained d t h a then E a b else 0) := by
      exact sum_nonneg fun b _ => by split; exact miss_pos _ _; exact le_rfl
    have base : 0 ≤ (if bad a then q^2 else 0) := by split <;> positivity
    rw [localLoss]
    by_cases poorA : w.2 ∈ poor W ε (onPlane w a)
    · rw [ite_eq_left poorA]
      exact add_nonneg base nonneg
    rw [ite_eq_right poorA]
    split
    · change (∑ u, ∑ s, E a (s,u)) ≤ _
      rw [sum_comm,← Fintype.sum_prod_type (E a)]
      by_cases good : explained d t h a
      · simp only [good,ite_true]
        exact le_add_of_nonneg_left base
      have fail : bad a := by
        refine ⟨le_trans (le_of_not_gt fun low => poorA (mem_filter.mpr ⟨mem_univ _,low⟩))
          (sum_le_sum (fun z _ => transfer a z)),good⟩
      rw [ite_eq_left fail]
      refine le_trans ?_ (le_add_of_nonneg_right nonneg)
      calc (∑ b, E a b) ≤ ∑ _b : F × F, (1:ℝ) :=
             sum_le_sum fun b _ => by unfold E miss; split <;> norm_num
           _ = q^2 := by simp [q,pow_two]
    · exact add_nonneg base nonneg
  refine (sum_le_sum (s := univ) (fun a _ => per a)).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  have ok : (∑ a, ∑ b, if explained d t h a then E a b else 0) ≤ 2*β*q^4 :=
    explained_loss w f v hv room g deg spec
  have total := add_le_add (mul_le_mul_of_nonneg_right count (sq_nonneg q)) ok
  refine total.trans_eq ?_
  unfold β q
  ring

end General.Compressed.LineTest
