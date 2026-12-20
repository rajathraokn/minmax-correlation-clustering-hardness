import PlaneJets
import LineRestriction

namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {m d : ℕ}

abbrev Surface (F : Type) [Field F] := MvPolynomial (Fin 2) F
abbrev Equation (F : Type) [Field F] := Polynomial (Surface F)

noncomputable def translateAt (o : F × F) : Surface F →+* Surface F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun i => MvPolynomial.C (coord o i)+MvPolynomial.X i)

noncomputable def affineRay (o : F × F) (z : F) : Surface F →+* F[X] :=
  (ray (coord (1,z))).comp (translateAt o)

theorem affineRay_eq (o : F × F) (z : F) (P : Surface F) :
    affineRay o z P =
      MvPolynomial.aeval (fun i => C (coord o i) + C (coord (1,z) i)*X) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [affineRay,ray,translateAt,algebraMap_eq]
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp]
    simp [affineRay,ray,translateAt]

theorem affineRay_degree (o : F × F) (z : F) (P : Surface F) :
    (affineRay o z P).natDegree ≤ P.totalDegree := by
  rw [affineRay_eq]
  have low (i : Fin 2) : (C (coord o i) + C (coord (1,z) i)*X).natDegree ≤ 1 :=
    (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  simpa only [Nat.mul_one] using MvPolynomial.natDegree_aeval_le_mul low P

theorem affineRay_eval (o : F × F) (z t : F) :
    (evalRingHom t).comp (affineRay o z) = MvPolynomial.eval (coord (through o z (o.1+t))) := by
  apply RingHom.ext
  intro P
  rw [RingHom.comp_apply,coe_evalRingHom,affineRay_eq,Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
  congr 2
  funext i
  by_cases hi : i = 0 <;> simp [coord,through,hi] ; ring

noncomputable def atPoint (P : Equation F) (o : F × F) (v : F) :=
  (P.map (MvPolynomial.eval (coord o))).eval v

noncomputable def restrictEq (P : Equation F) (o : F × F) (z : F) (g : F[X]) :=
  (P.map (affineRay o z)).eval g

theorem restrict_eval (P : Equation F) (o : F × F) (z : F) (g : F[X]) (t : F) :
    (restrictEq P o z g).eval t = atPoint P (through o z (o.1+t)) (g.eval t) := by
  change (evalRingHom t) ((P.map (affineRay o z)).eval g) = _
  rw [← eval_map_apply,Polynomial.map_map,affineRay_eval]
  rfl

structure Bounded (P : Equation F) (m : ℕ) : Prop where
  z : P.natDegree ≤ m
  xy : ∀ i, (P.coeff i).totalDegree ≤ 2*m

theorem Bounded.iter {P : Equation F} (b : Bounded P m) (k : ℕ) :
    Bounded (derivative^[k] P) m := by
  refine ⟨(natDegree_iterate_derivative P k).trans ((Nat.sub_le _ _).trans b.z),fun i => ?_⟩
  rw [coeff_iterate_derivative]
  exact (MvPolynomial.totalDegree_smul_le _ _).trans (b.xy _)

theorem restrict_degree (P : Equation F) (b : Bounded P m) (o : F × F) (z : F)
    (g : F[X]) (hd : g.natDegree ≤ d) :
    (restrictEq P o z g).natDegree ≤ (d+2)*m := by
  rw [restrictEq,eval_map,eval₂_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have le : i ≤ m := (Nat.le_of_lt_succ (mem_range.mp hi)).trans b.z
  refine natDegree_mul_le.trans (le_trans (Nat.add_le_add
    ((affineRay_degree _ _ _).trans (b.xy i))
    ((natDegree_pow_le).trans (Nat.mul_le_mul le hd))) ?_)
  rw [Nat.add_mul,Nat.mul_comm m d,Nat.add_comm]

end General.Compressed.LineTest
