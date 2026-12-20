import PlaneLift

/-! Truncate the polynomial lift in the two spatial variables.
The degree of the untruncated lift can exceed the field size. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {n d : ℕ}

noncomputable def ray (x : Vec F n) : MvPolynomial (Fin n) F →+* F[X] :=
  MvPolynomial.eval₂Hom C (fun i => C (x i)*X)

theorem ray_eq (x : Vec F n) (P : MvPolynomial (Fin n) F) : ray x P = radial P x := by
  conv_lhs => rw [P.as_sum,map_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [ray,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_monomial,
    MvPolynomial.eval_monomial,← C_mul_X_pow_eq_monomial,Finsupp.prod,
    mul_pow,prod_mul_distrib,← prod_pow_eq_pow_sum,weight,Finsupp.sum,
    map_mul,map_prod,map_pow,mul_assoc]

theorem cut_ray (P : MvPolynomial (Fin n) F) (x : Vec F n) (g : F[X])
    (hd : g.natDegree ≤ d) (eq : ∀ i ≤ d, (ray x P).coeff i = g.coeff i) :
    ∀ t : F, MvPolynomial.eval (t • x) (cut d P) = g.eval t := by
  intro t
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd) t,cut,map_sum]
  have e : (∑ i ∈ range (d+1), g.coeff i * t^i) =
      ∑ i ∈ range (d+1), (radial P x).coeff i * t^i := by
    refine sum_congr rfl fun i hi => ?_
    rw [← ray_eq,eq i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [e]
  simp only [radial,finsetSum_coeff,sum_mul,coeff_monomial]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun s _ => ?_
  simp [Finsupp.single_apply,MvPolynomial.eval_monomial,Finsupp.prod,Pi.smul_apply,
    smul_eq_mul,mul_pow,prod_mul_distrib,← prod_pow_eq_pow_sum,weight,Finsupp.sum]
  split <;> ring

noncomputable def branch (d : ℕ) (P : Polynomial (MvPolynomial (Fin n) F)) (c a : F) :=
  cut d (liftRoot P (MvPolynomial.C c) (MvPolynomial.C a) d)

theorem branch_line (P : Polynomial (MvPolynomial (Fin n) F)) (c a : F)
    (x : Vec F n) (g : F[X]) (hd : g.natDegree ≤ d)
    (root : (P.map (ray x)).eval g = 0) (center : g.eval 0 = c)
    (simple : a * ((P.map (ray x)).derivative.eval g).eval 0 = 1) (t : F) :
    MvPolynomial.eval (t • x) (branch d P c a) = g.eval t := by
  refine cut_ray _ _ _ hd (fun i hi => ?_) t
  rw [lift_map]
  simpa only [ray,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_C] using
    lift_coeff (P.map (ray x)) g c a root center simple hi

end General.Compressed.LineTest
