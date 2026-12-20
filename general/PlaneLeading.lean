import PlanePolynomial
import PlaneDeriv

namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {m d : ℕ}

theorem top_formula (P : Equation F) (o : F × F) (b : F) :
    jetsOf P P.natDegree o b =
      (P.natDegree.factorial : F) * MvPolynomial.eval (coord o) P.leadingCoeff := by
  let k := P.natDegree
  have eq : derivative^[k] P = C (k.factorial • P.leadingCoeff) := by
    ext j
    cases j with
    | zero => rw [coeff_iterate_derivative,zero_add,Nat.descFactorial_self,coeff_C_zero]; rfl
    | succ j =>
      rw [coeff_eq_zero_of_natDegree_lt ((natDegree_iterate_derivative P k).trans_lt
        (by unfold k; omega)),coeff_C_of_ne_zero (Nat.succ_ne_zero _)]
  change ((derivative^[k] P).map _).eval b = _
  rw [eq,map_C,eval_C,map_nsmul,nsmul_eq_mul]

theorem vertical (P : Surface F) (hp : P.totalDegree ≤ 2*m) (s a : F) :
    Low ((d+2)*m) (fun t => a * MvPolynomial.eval (coord (s,t)) P) := by
  have hc (i : Fin 2) : Low 1 (fun t : F => coord (s,t) i) := by
    by_cases h : i = 0
    · exact ⟨C s,by simp,fun _ => by simp [coord,h]⟩
    · exact ⟨X,natDegree_X_le,fun _ => by simp [coord,h]⟩
  obtain ⟨Q,hQ,e⟩ := (substitute P hp _ hc).scale a
  refine ⟨Q,?_,fun t => by rw [e]; exact mul_comm _ _⟩
  rw [Nat.mul_one] at hQ
  exact hQ.trans (Nat.mul_le_mul_right _ (by omega))

variable [Fintype F]
theorem piece_detect (c : Box m → F) (size : m < Fintype.card F) (k : Fin m)
    (ne : piece c k ≠ 0) : ∃ p, sliceValue c k p ≠ 0 := by
  by_contra! h
  have zero (i j : Fin m) : c (i,j,k) = 0 := by
    refine series_unique size (fun u => c (i,u,k)) ?_ j
    intro y
    refine series_unique size (fun v => ∑ u : Fin m, c (v,u,k) * y ^ (u:ℕ)) ?_ i
    intro x
    refine Eq.trans ?_ (h (x,y))
    simp only [sliceValue,sum_mul]
    exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
  exact ne (by simp [piece,zero])

theorem leading_point (c : Box m → F) (size : m < Fintype.card F) (ne : c ≠ 0) :
    ∃ p, MvPolynomial.eval (coord p) (assemble c).leadingCoeff ≠ 0 := by
  have nz := leadingCoeff_ne_zero.mpr (assemble_ne c size ne)
  have lt : (assemble c).natDegree < m := by
    by_contra h
    apply nz
    change (assemble c).coeff (assemble c).natDegree = 0
    conv_lhs => lhs; rw [assemble]
    rw [finsetSum_coeff]
    exact sum_eq_zero fun j _ => coeff_monomial_of_ne _ (by omega)
  let k : Fin m := ⟨_,lt⟩
  have eq : (assemble c).leadingCoeff = piece c k := assemble_coeff c k
  rw [eq] at nz ⊢
  simp_rw [piece_eval]
  exact piece_detect c size k nz

end General.Compressed.LineTest
