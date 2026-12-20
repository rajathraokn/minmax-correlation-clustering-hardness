import ClauseResidual
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Quotient certificates for the clause index grid. Each verifier
identity needs just one scalar value per coordinate in addition to
the literal evaluations. -/
namespace General.Compressed.ClauseField
open MvPolynomial Finset
variable {F : Type} [Field F] {n : ℕ}

noncomputable def factor (S : Fin n → Finset F) (i : Fin n) : MvPolynomial (Fin n) F :=
  ∏ a ∈ S i, (X i - C a)

noncomputable def residual (S : Fin n → Finset F) (P : MvPolynomial (Fin n) F)
    (Q : Fin n → MvPolynomial (Fin n) F) := P - ∑ i, factor S i * Q i

theorem residual_grid (S : Fin n → Finset F) (P : MvPolynomial (Fin n) F)
    (Q : Fin n → MvPolynomial (Fin n) F) (x : Fin n → F) (hx : ∀ i, x i ∈ S i) :
    eval x (residual S P Q) = eval x P := by
  rw [residual,map_sub,map_sum,sub_eq_self]
  refine sum_eq_zero fun i _ => ?_
  rw [map_mul,factor,map_prod]
  exact mul_eq_zero_of_left (prod_eq_zero (hx i) (by simp)) _

theorem residual_degree {S : Fin n → Finset F} {P : MvPolynomial (Fin n) F}
    {Q : Fin n → MvPolynomial (Fin n) F} {d b D : ℕ}
    (size : ∀ i, (S i).card ≤ b) (hp : P.totalDegree ≤ d)
    (hq : ∀ i, (Q i).totalDegree ≤ D) :
    (residual S P Q).totalDegree ≤ max d (b+D) := by
  refine (totalDegree_sub _ _).trans (max_le_max hp (totalDegree_finsetSum_le ?_))
  intro i _
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ (hq i))
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (size i))
  simpa using sum_le_sum (s := S i) (fun a _ =>
    show (X i - C a : MvPolynomial (Fin n) F).totalDegree ≤ 1 from
      (totalDegree_sub _ _).trans (by simp))

theorem grid_certificate (S : Fin n → Finset F) (ne : ∀ i, (S i).Nonempty)
    (P : MvPolynomial (Fin n) F) :
    (∀ x, (∀ i, x i ∈ S i) → eval x P = 0) ↔
      ∃ Q : Fin n → MvPolynomial (Fin n) F,
        (∀ i, (Q i).totalDegree ≤ P.totalDegree) ∧ residual S P Q = 0 := by
  classical
  constructor
  · intro h
    obtain ⟨g,b,e⟩ := combinatorial_nullstellensatz_exists_linearCombination S ne P h
    refine ⟨fun i => if factor S i = 0 then 0 else g i, ?_, ?_⟩
    · intro i
      dsimp only
      split
      · simp
      next nz =>
        by_cases z : g i = 0
        · simp [z]
        have hle : (factor S i * g i).totalDegree ≤ P.totalDegree := b i
        rw [totalDegree_mul_of_isDomain nz z] at hle
        omega
    · rw [residual,sub_eq_zero]
      refine e.trans ?_
      rw [Finsupp.linearCombination_apply,Finsupp.sum_fintype]
      · refine sum_congr rfl fun i _ => ?_
        change g i * factor S i = _
        split
        next z => rw [z,mul_zero,zero_mul]
        · exact mul_comm _ _
      · simp
  · rintro ⟨Q,_,hQ⟩ x hx
    rw [← residual_grid S P Q x hx,hQ,map_zero]

end General.Compressed.ClauseField
