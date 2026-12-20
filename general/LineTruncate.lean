import LineTensor

/-! Drop all high-degree monomials at once. Along a radial line the
coefficient of each degree is the sum of the terms of that degree.
Only the preliminary total degree must be smaller than the field. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {n d : ℕ}

def weight (s : Fin n →₀ ℕ) := s.sum fun _ i => i

noncomputable def radial (P : MvPolynomial (Fin n) F) (x : Vec F n) : F[X] :=
  ∑ s ∈ P.support, monomial (weight s)
    (MvPolynomial.eval x (MvPolynomial.monomial s (P.coeff s)))

noncomputable def cut (d : ℕ) (P : MvPolynomial (Fin n) F) :=
  ∑ s ∈ P.support with weight s ≤ d, MvPolynomial.monomial s (P.coeff s)

theorem cut_degree (P : MvPolynomial (Fin n) F) : (cut d P).totalDegree ≤ d := by
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (mem_filter.mp hs).2

theorem radial_degree (P : MvPolynomial (Fin n) F) (x : Vec F n) :
    (radial P x).natDegree ≤ P.totalDegree := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [radial,finsetSum_coeff]
  refine sum_eq_zero fun s hs => coeff_eq_zero_of_natDegree_lt ?_
  exact (natDegree_monomial_le _).trans_lt ((MvPolynomial.le_totalDegree hs).trans_lt hk)

theorem radial_eval (P : MvPolynomial (Fin n) F) (x : Vec F n) (t : F) :
    (radial P x).eval t = MvPolynomial.eval (t • x) P := by
  conv_rhs => rw [P.as_sum,map_sum]
  rw [radial,eval_finsetSum]
  refine sum_congr rfl fun s _ => ?_
  simp only [eval_monomial,MvPolynomial.eval_monomial,Finsupp.prod,Pi.smul_apply,
    smul_eq_mul,mul_pow,prod_mul_distrib,← prod_pow_eq_pow_sum,weight,Finsupp.sum]
  ring

theorem cut_eval (P : MvPolynomial (Fin n) F) (x : Vec F n)
    (h : (radial P x).natDegree ≤ d) :
    MvPolynomial.eval x (cut d P) = MvPolynomial.eval x P := by
  have e := eval_eq_sum_range' (Nat.lt_succ_of_le h) (1 : F)
  rw [radial_eval,one_smul] at e
  rw [cut,map_sum,e]
  simp only [radial,finsetSum_coeff,one_pow,mul_one,coeff_monomial]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  simp [Finsupp.single_apply]

variable [Fintype F]

theorem cut_code (P : MvPolynomial (Fin n) F) (hd : P.totalDegree < Fintype.card F)
    (low : ∀ x : Vec F n, Low d (fun t : F => word P (t • x))) :
    word P ∈ code F n d := by
  classical
  by_cases h : P.totalDegree ≤ d
  · exact mem_code.mpr ⟨P,h,rfl⟩
  refine mem_code.mpr ⟨cut d P,cut_degree P,funext fun x => cut_eval P x ?_⟩
  obtain ⟨Q,hQ,eQ⟩ := low x
  have he : radial P x = Q := by
    by_contra ne
    have root := root_count id Function.injective_id (radial P x-Q) (sub_ne_zero.mpr ne)
      (fun _ => True) (fun t _ => by rw [id,eval_sub,radial_eval,eQ]; exact sub_self _)
    simp only [filter_true,card_univ] at root
    exact (not_le.mpr hd) (root.trans ((natDegree_sub_le _ _).trans
      (max_le (radial_degree P x) (hQ.trans (not_le.mp h).le))))
  exact he.symm ▸ hQ

theorem all_lines_code (r : Fin (d+1) ↪ F) (g : Vec F n → F)
    (hq : n*(d+1) < Fintype.card F)
    (low : ∀ x y, Low d (fun t : F => g (x+t • y))) : g ∈ code F n d := by
  obtain ⟨P,hP,rfl⟩ := tensor r g low
  exact cut_code P (hP.trans_lt hq) (fun x => by simpa only [zero_add] using low 0 x)

end General.Compressed.LineTest
