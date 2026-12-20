import LineSound
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.SchwartzZippel

namespace General.Compressed.LineTest
open Finset MvPolynomial

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

abbrev Vec (F : Type) (n : ℕ) := Fin n → F

noncomputable def word (P : MvPolynomial (Fin n) F) (x : Vec F n) := eval x P

/-- Count functions rather than syntactically distinct polynomials. -/
noncomputable def code (F : Type) [Field F] [Fintype F] (n d : ℕ) :
    Finset (Vec F n → F) := by
  classical
  exact univ.filter fun f => ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ word P = f

omit [DecidableEq F] in
theorem mem_code {d : ℕ} {f : Vec F n → F} :
    f ∈ code F n d ↔ ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ word P = f := by
  classical
  simp [code]

theorem zero_count {P : MvPolynomial (Fin n) F} (hp : P ≠ 0) :
    (univ.filter (fun x : Vec F n => eval x P = 0)).card * Fintype.card F ≤
      P.totalDegree * Fintype.card (Vec F n) := by
  have h := schwartz_zippel_totalDegree hp univ
  simp only [card_univ, Fintype.piFinset_univ] at h
  have k := (div_le_div_iff₀ (by positivity) (by positivity)).mp h
  simp only [Vec,Fintype.card_fun,Fintype.card_fin]
  exact_mod_cast k

theorem separation {P Q : MvPolynomial (Fin n) F} {d : ℕ} (hne : P ≠ Q)
    (hp : P.totalDegree ≤ d) (hq : Q.totalDegree ≤ d)
    {t : ℝ} (ht : (d : ℝ) ≤ t * Fintype.card F) :
    score (word P) (word Q) ≤ t * Fintype.card (Vec F n) := by
  have bound := (zero_count (sub_ne_zero.mpr hne)).trans
    (Nat.mul_le_mul_right _ ((totalDegree_sub P Q).trans (max_le hp hq)))
  have h : score (word P) (word Q) * (Fintype.card F : ℝ) ≤
      (d : ℝ) * Fintype.card (Vec F n) := by
    have count (a b : Vec F n → F) : score a b =
        ((univ.filter fun x => a x = b x).card : ℝ) := by
      simp only [score,hit, ← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [count]
    unfold word
    simp only [map_sub,sub_eq_zero] at bound
    exact_mod_cast bound
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < Fintype.card F by positivity)
  exact h.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq (by ring))

theorem code_sep {d : ℕ} {τ : ℝ} (h : (d : ℝ) ≤ τ^2 / 2 * Fintype.card F) :
    ∀ a ∈ code F n d, ∀ b ∈ code F n d, a ≠ b →
      score a b ≤ τ^2 / 2 * Fintype.card (Vec F n) := by
  intro a ha b hb ne
  obtain ⟨P,hp,rfl⟩ := mem_code.mp ha
  obtain ⟨Q,hq,rfl⟩ := mem_code.mp hb
  exact separation (fun e => ne (congrArg word e)) hp hq h

theorem far_monomial (j : Fin n) {d : ℕ} {τ : ℝ}
    (h : ((d+1 : ℕ) : ℝ) ≤ τ * Fintype.card F) :
    ∀ g ∈ code F n d, score (word (X j ^ (d+1))) g ≤ τ * Fintype.card (Vec F n) := by
  intro g hg
  obtain ⟨Q,hq,rfl⟩ := mem_code.mp hg
  have deg : (X j ^ (d+1) : MvPolynomial (Fin n) F).totalDegree = d+1 :=
    totalDegree_X_pow _ _
  exact separation (fun e => by rw [e] at deg; omega) deg.le (hq.trans (Nat.le_succ _)) h

end General.Compressed.LineTest
