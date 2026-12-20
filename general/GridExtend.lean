import GridIdeal
import CslibFrontier.Foundations.Data.Code.LowDegreeExtension
import CslibFrontier.Foundations.Data.MvPolynomial.Shift
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution

namespace General.Compressed.ClauseField
open MvPolynomial Finset

abbrev Poly (F : Type) [Field F] (m : ℕ) := MvPolynomial (Fin m) F
abbrev Address (b m : ℕ) := Fin m → Fin b
variable {F : Type} [Field F] {m b : ℕ} (e : Fin b ↪ F)

noncomputable def extend (f : Address b m → F) : Poly F m :=
  Classical.choose (Cslib.Code.exists_degreeOf_le_eval_eq_lowDegreeExtension e f)

theorem extend_degree (f : Address b m → F) :
    (extend e f).totalDegree ≤ m*b := by
  have h := (Classical.choose_spec
    (Cslib.Code.exists_degreeOf_le_eval_eq_lowDegreeExtension e f)).1
  refine (totalDegree_le_card_mul_of_degreeOf_le h).trans ?_
  simp only [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

theorem extend_at (f : Address b m → F) (x : Address b m) :
    eval (fun i => e (x i)) (extend e f) = f x :=
  (Classical.choose_spec (Cslib.Code.exists_degreeOf_le_eval_eq_lowDegreeExtension e f)).2.2 x

theorem extend_all (f : Address b m → F) (x : Fin m → F) :
    eval x (extend e f) = Cslib.Code.lowDegreeExtension e f x :=
  (Classical.choose_spec (Cslib.Code.exists_degreeOf_le_eval_eq_lowDegreeExtension e f)).2.1 x

theorem eval_comp {n : ℕ} (x : Fin n → F) (a : Fin m → Poly F n) (p : Poly F m) :
    eval x (aeval a p) = eval (fun i => eval x (a i)) p := by
  simp only [← aeval_eq_eval,comp_aeval_apply]

noncomputable def sides (e : Fin b ↪ F) (_ : Fin m) : Finset F := univ.map e

omit [Field F] in
theorem sides_at (x : Address b m) (i : Fin m) : e (x i) ∈ sides e i :=
  mem_map.mpr ⟨_,mem_univ _,rfl⟩

omit [Field F] in
theorem sides_cover (x : Fin m → F) (hx : ∀ i, x i ∈ sides e i) :
    ∃ u : Address b m, (fun i => e (u i)) = x := by
  choose u _ hu using fun i => mem_map.mp (hx i)
  exact ⟨u,funext hu⟩

end General.Compressed.ClauseField
