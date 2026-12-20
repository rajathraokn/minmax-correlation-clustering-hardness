import ProductGame

namespace General.Compressed

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded

variable {E A B : Type} [Fintype E]

noncomputable def freq (e : E → Arc A B) (y : ℕ) : ℝ :=
  ((Finset.univ.filter fun i => (e i).dst = y).card : ℝ)

noncomputable def coeff (e : E → Arc A B) (y : ℕ) : ℝ :=
  1 / ((Fintype.card E : ℝ) * freq e y)

noncomputable def weight (e : E → Arc A B) (p : E × E) : ℝ :=
  if (e p.1).dst = (e p.2).dst then coeff e (e p.1).dst else 0

noncomputable def collision [DecidableEq B] (e : E → Arc A B) (f g : ℕ → A) : ℝ :=
  ∑ p : E × E, weight e p * (if (e p.1).constraint (f (e p.1).src) =
    (e p.2).constraint (g (e p.2).src) then (1:ℝ) else 0)

theorem coeff_nonneg (e : E → Arc A B) (y : ℕ) : 0 ≤ coeff e y := by
  unfold coeff freq
  positivity

theorem weight_nonneg (e : E → Arc A B) (p : E × E) : 0 ≤ weight e p := by
  unfold weight
  split
  · exact coeff_nonneg _ _
  · exact le_rfl

theorem freq_pos (e : E → Arc A B) (i : E) : 0 < freq e (e i).dst :=
  Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩)

theorem weight_row (e : E → Arc A B) (i : E) :
    ∑ j : E, weight e (i,j) = 1 / (Fintype.card E : ℝ) := by
  have h := freq_pos e i
  have : Nonempty E := ⟨i⟩
  have n : (0 : ℝ) < Fintype.card E := Nat.cast_pos.mpr Fintype.card_pos
  simp only [weight,eq_comm (a := (e i).dst),← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  change freq e (e i).dst * coeff e (e i).dst = _
  unfold coeff
  field_simp

theorem weight_sum_le (e : E → Arc A B) : ∑ p, weight e p ≤ 1 := by
  rw [Fintype.sum_prod_type]
  simp only [weight_row,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,one_div]
  exact mul_inv_le_one

end General.Compressed
