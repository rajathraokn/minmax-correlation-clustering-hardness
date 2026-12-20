import PlaneFan
import PlaneOracle

/-! Distinct slopes through o have disjoint noncentral points. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

theorem fan_score (o : F × F) (h g : F × F → F) (Z : Finset F) {ε : ℝ}
    (good : ∀ z ∈ Z, ε*Fintype.card F ≤ ∑ s, hit (h (through o z s)) (g (through o z s))) :
    (Z.card : ℝ) * (ε*Fintype.card F-1) ≤ score h g := by
  let H := fun x => hit (h x) (g x)
  let S := univ.erase o.1
  have row (z) (hz : z ∈ Z) : ε*Fintype.card F-1 ≤ ∑ s ∈ S, H (through o z s) := by
    have e : ε*Fintype.card F ≤ ∑ s, H (through o z s) := good z hz
    rw [← add_sum_erase _ _ (mem_univ o.1)] at e
    have b : H (through o z o.1) ≤ 1 := by unfold H hit; split <;> norm_num
    unfold S
    linarith
  have total := sum_le_sum row
  rw [sum_const,nsmul_eq_mul,sum_comm] at total
  refine total.trans ?_
  rw [score,Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset o.1 univ) (fun _ _ _ =>
    sum_nonneg fun _ _ => hit_nonneg _ _))
  refine sum_le_sum fun s hs => ?_
  let y := fun z => o.2-o.1*z+s*z
  have inj : Function.Injective y := by
    intro z z' e
    have ns : s-o.1 ≠ 0 := sub_ne_zero.mpr (ne_of_mem_erase hs)
    apply mul_left_cancel₀ ns
    unfold y at e
    linear_combination e
  change (∑ z ∈ Z, H (s,y z)) ≤ ∑ u, H (s,u)
  rw [← sum_image (f := fun u => H (s,u)) inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hit_nonneg _ _

theorem fan_explained (o : F × F) (h g : F × F → F) (Z : Finset F)
    {t ε : ℝ} (low : BiLow d g) (eq : h o = g o)
    (good : ∀ z ∈ Z, ε*Fintype.card F ≤ ∑ s, hit (h (through o z s)) (g (through o z s)))
    (many : ε*Fintype.card F/2 ≤ (Z.card : ℝ)) (size : 2 ≤ ε*Fintype.card F)
    (rate : 6*t ≤ ε^2) : explained d t h o := by
  refine ⟨g,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,low⟩,?_⟩,eq⟩
  refine le_trans ?_ (fan_score o h g Z good)
  rw [Fintype.card_prod,Nat.cast_mul]
  have p := mul_le_mul many (show ε*Fintype.card F/2 ≤ ε*Fintype.card F-1 by linarith)
    (by linarith) (Nat.cast_nonneg _)
  linarith only [p,mul_le_mul_of_nonneg_right rate (sq_nonneg (Fintype.card F : ℝ))]

end General.Compressed.LineTest
