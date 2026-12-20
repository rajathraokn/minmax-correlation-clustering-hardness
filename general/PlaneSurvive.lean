import PlaneCoverage

namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def survives (ε : ℝ) (h : F × F → F) (P : F → F → F → F)
    (B : F → F → Finset F) (o : F × F) :=
  univ.filter fun z =>
    let y := o.2-o.1*z
    o.1 ∉ B z y ∧ ε*Fintype.card F ≤ score (slopeWord h z y) (P z y) ∧ h o = P z y o.1

def strikes (B : F → F → Finset F) (o : F × F) :=
  univ.filter fun z => o.1 ∈ B z (o.2-o.1*z)

theorem vote_count (ε : ℝ) (h : F × F → F) (P : F → F → F → F)
    (B : F → F → Finset F) (o : F × F) :
    votes ε h P o ≤ ((survives ε h P B o).card : ℝ) + ((strikes B o).card : ℝ) := by
  let Z := survives ε h P B o
  let D := strikes B o
  have bound (z : F) : rich ε (slopeWord h z (o.2-o.1*z)) (P z (o.2-o.1*z)) o.1 ≤
      (if z ∈ Z then (1:ℝ) else 0) + (if z ∈ D then (1:ℝ) else 0) := by
    unfold rich
    split
    · split_ifs <;> norm_num
    next rate =>
      simp only [hit,slopeWord,sub_add_cancel,Prod.mk.eta]
      by_cases fail : z ∈ D
      · rw [ite_eq_left fail]; split_ifs <;> norm_num
      rw [ite_eq_right fail,add_zero]
      split
      next eq =>
        have ok : z ∈ Z := mem_filter.mpr ⟨mem_univ _,
          fun e => fail (mem_filter.mpr ⟨mem_univ _,e⟩),not_lt.mp rate,eq⟩
        rw [ite_eq_left ok]
      · split <;> norm_num
  have b := sum_le_sum (s := univ) (fun z _ => bound z)
  simpa only [votes,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,
    nsmul_eq_mul,mul_one,Z,D] using b

theorem total_strikes (B : F → F → Finset F) :
    (∑ o, ((strikes B o).card : ℝ)) = ∑ z, ∑ y, ((B z y).card : ℝ) := by
  have e (o) : ((strikes B o).card : ℝ) =
      ∑ z, if o.1 ∈ B z (o.2-o.1*z) then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [Fintype.sum_prod_type]
  have changeY (s : F) :
      (∑ t, if s ∈ B z (t-s*z) then (1:ℝ) else 0) =
        ∑ y, if s ∈ B z y then (1:ℝ) else 0 := by
    simp only [sub_eq_add_neg]
    exact Equiv.sum_comp (Equiv.addRight (-(s*z))) (fun y => if s ∈ B z y then (1:ℝ) else 0)
  simp_rw [changeY]
  rw [sum_comm]
  simp only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]

end General.Compressed.LineTest
