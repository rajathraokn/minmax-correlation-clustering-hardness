import GridIdeal

namespace General.Compressed.ClauseField
open MvPolynomial Finset Function

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Lagrange basis polynomial in the new variable `X 0`. -/
noncomputable def tagBasis (m : ℕ) (tag : ι → F) (i : ι) :
    MvPolynomial (Fin (m + 1)) F :=
  ∏ j ∈ univ.erase i, (C (tag i - tag j)⁻¹ * (X 0 - C (tag j)))

/-- The combined polynomial. -/
noncomputable def combine {m : ℕ} (tag : ι → F) (Q : ι → MvPolynomial (Fin m) F) :
    MvPolynomial (Fin (m + 1)) F :=
  ∑ i, tagBasis m tag i * rename Fin.succ (Q i)

/-! ### Evaluation -/

theorem eval_tagBasis {m : ℕ} {tag : ι → F} (htag : Injective tag)
    (i k : ι) (x : Fin m → F) :
    eval (Fin.cons (tag k) x : Fin (m + 1) → F) (tagBasis m tag i)
      = if i = k then 1 else 0 := by
  unfold tagBasis
  rw [map_prod]
  split_ifs with h
  · subst k
    apply prod_eq_one
    intro j hj
    have hne : tag i - tag j ≠ 0 :=
      sub_ne_zero.mpr (htag.ne (ne_of_mem_erase hj).symm)
    simp [hne]
  · apply prod_eq_zero (i := k) (mem_erase.mpr ⟨Ne.symm h, mem_univ k⟩)
    simp

theorem eval_combine {m : ℕ} {tag : ι → F} (htag : Injective tag)
    (Q : ι → MvPolynomial (Fin m) F) (k : ι) (x : Fin m → F) :
    eval (Fin.cons (tag k) x : Fin (m + 1) → F) (combine tag Q) = eval x (Q k) := by
  have hx : ((Fin.cons (tag k) x : Fin (m + 1) → F) ∘ Fin.succ) = x :=
    funext fun j => Fin.cons_succ _ _ _
  rw [combine, map_sum]
  simp only [map_mul, eval_rename, hx, eval_tagBasis htag]
  simp

/-! ### Degree bound -/

theorem tag_factor (m : ℕ) (c t : F) :
    (C c * (X 0 - C t) : MvPolynomial (Fin (m + 1)) F).totalDegree ≤ 1 := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · simp
  · rw [totalDegree_C]; exact Nat.zero_le _

theorem totalDegree_tagBasis (m : ℕ) (tag : ι → F) (i : ι) :
    (tagBasis m tag i).totalDegree ≤ Fintype.card ι := by
  unfold tagBasis
  calc _ ≤ ∑ j ∈ univ.erase i,
          (C (tag i - tag j)⁻¹ * (X 0 - C (tag j)) :
            MvPolynomial (Fin (m + 1)) F).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ _j ∈ univ.erase i, 1 :=
        sum_le_sum fun j _ => tag_factor m _ _
    _ = (univ.erase i).card := (card_eq_sum_ones _).symm
    _ ≤ Fintype.card ι := card_le_univ _

theorem totalDegree_combine {m D : ℕ} (tag : ι → F)
    (Q : ι → MvPolynomial (Fin m) F) (hQ : ∀ i, (Q i).totalDegree ≤ D) :
    (combine tag Q).totalDegree ≤ D + Fintype.card ι := by
  unfold combine
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [add_comm D]
  exact add_le_add (totalDegree_tagBasis m tag i)
    ((totalDegree_rename_le _ _).trans (hQ i))



end General.Compressed.ClauseField
