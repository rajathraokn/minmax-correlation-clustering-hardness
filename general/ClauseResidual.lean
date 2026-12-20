import ClauseField
import LineCode

/-! An identity residual need only agree with the clause products on
the embedded clauses. Its behavior off that set is controlled by degree. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL MvPolynomial Finset LineTest

variable {F : Type} [Field F] {n : ℕ}

theorem residual_ne {φ : CNF ℕ} (no : φ ∉ ThreeSAT) (width : ∀ c ∈ φ, c.length ≤ 3)
    (h : ℕ → F) (P : MvPolynomial (Fin n) F)
    (atClause : ∀ c ∈ φ, ∃ x : Vec F n, eval x P = term h c) : P ≠ 0 := by
  intro eq
  apply no
  refine (three_iff F φ).mpr ⟨width,h,fun c hc => ?_⟩
  obtain ⟨x,hx⟩ := atClause c hc
  rw [← hx,eq,map_zero]

theorem residual_bound [Fintype F] [DecidableEq F] {φ : CNF ℕ}
    (no : φ ∉ ThreeSAT) (width : ∀ c ∈ φ, c.length ≤ 3)
    (h : ℕ → F) (P : MvPolynomial (Fin n) F)
    (atClause : ∀ c ∈ φ, ∃ x : Vec F n, eval x P = term h c)
    {D : ℕ} (deg : P.totalDegree ≤ D) :
    (univ.filter (fun x : Vec F n => eval x P = 0)).card * Fintype.card F ≤
      D * Fintype.card (Vec F n) :=
  (zero_count (residual_ne no width h P atClause)).trans (Nat.mul_le_mul_right _ deg)

end General.Compressed.ClauseField
