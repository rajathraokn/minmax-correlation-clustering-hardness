import PlaneSubst
import PlaneBox

namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {m d : ℕ}

noncomputable def piece (c : Box m → F) (k : Fin m) : Surface F :=
  ∑ i : Fin m, ∑ j : Fin m, MvPolynomial.C (c (i,j,k)) *
    (MvPolynomial.X 0 ^ (i:ℕ) * MvPolynomial.X 1 ^ (j:ℕ))

noncomputable def assemble (c : Box m → F) : Equation F :=
  ∑ k : Fin m, monomial (k:ℕ) (piece c k)

theorem piece_eval (c : Box m → F) (k : Fin m) (p : F × F) :
    MvPolynomial.eval (coord p) (piece c k) = sliceValue c k p := by
  simp [piece,coord,sliceValue]

theorem assemble_eval (c : Box m → F) (h : F × F → F) (o : F × F) :
    atPoint (assemble c) o (h o) = graphEval h c o := by
  rw [graph_slices]
  simp only [atPoint,assemble,Polynomial.map_sum,map_monomial,eval_finsetSum,
    eval_monomial,piece_eval]

theorem piece_degree (c : Box m → F) (k : Fin m) : (piece c k).totalDegree ≤ 2*m := by
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ =>
    MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (Nat.add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  simp only [MvPolynomial.totalDegree_X,mul_one]
  omega

theorem assemble_coeff (c : Box m → F) (k : Fin m) :
    (assemble c).coeff (k:ℕ) = piece c k := by
  rw [assemble,finsetSum_coeff,sum_eq_single k]
  · exact coeff_monomial_same _ _
  · intro j _ ne
    exact coeff_monomial_of_ne _ (Fin.val_ne_of_ne ne.symm)
  · simp

theorem assemble_bounded (c : Box m → F) : Bounded (assemble c) m := by
  constructor
  · exact natDegree_sum_le_of_forall_le _ _ fun k _ => (natDegree_monomial_le _).trans k.isLt.le
  · intro i
    by_cases hi : i < m
    · exact (congrArg MvPolynomial.totalDegree (assemble_coeff c ⟨i,hi⟩)).trans_le
        (piece_degree c _)
    · have h : (assemble c).coeff i = 0 := by
        rw [assemble,finsetSum_coeff]
        exact sum_eq_zero fun j _ => coeff_monomial_of_ne _ (by omega)
      rw [h,MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _

variable [Fintype F]
theorem assemble_ne (c : Box m → F) (size : m < Fintype.card F) (ne : c ≠ 0) :
    assemble c ≠ 0 := by
  obtain ⟨k,p,h⟩ := slice_nonzero size c ne
  intro e
  apply h
  rw [← piece_eval,← assemble_coeff,e,coeff_zero,map_zero]

end General.Compressed.LineTest
