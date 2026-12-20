import ClauseResidual
import LineRestriction

/-! Conditional soundness for the scalar outer test. The uniform constraint
point and the two line seeds are independent. Each local polynomial view
can be chosen after fixing the entire point word. -/
namespace General.Compressed.LineTest
open Cslib.Complexity Cslib.Logic.PL Finset

abbrev Tape (F : Type) (n : ℕ) := Vec F n × Seeds F n

variable {F S : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [DecidableEq F] in
theorem exceptional_rate {I : ℕ} {η : ℝ} (hi : (I : ℝ) / Fintype.card F ≤ η) :
    (((I * Fintype.card (Vec F n) / Fintype.card F) * Fintype.card (Seeds F n) : ℕ) : ℝ) /
      Fintype.card (Tape F n) ≤ η := by
  have b := Nat.div_mul_le_self (I * Fintype.card (Vec F n)) (Fintype.card F)
  refine le_trans ?_ hi
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  rw [show Fintype.card (Tape F n) = Fintype.card (Vec F n) * Fintype.card (Seeds F n) from
    Fintype.card_prod _ _]
  exact_mod_cast (show I * Fintype.card (Vec F n) / Fintype.card F *
    Fintype.card (Seeds F n) * Fintype.card F ≤
      I * (Fintype.card (Vec F n) * Fintype.card (Seeds F n)) by
        rw [mul_right_comm, ← mul_assoc I]
        exact Nat.mul_le_mul_right _ b)

variable [Fintype S] [Nonempty S]

theorem sat_sound (φ : CNF ℕ) (no : φ ∉ ThreeSAT) (width : ∀ c ∈ φ, c.length ≤ 3)
    (j : Fin n) {d D I : ℕ} {ε τ E : ℝ} (ht : 0 < τ)
    (test : Weak (code F n d) line (Low d) τ E)
    (sep : (d : ℝ) ≤ τ^2 / 2 * Fintype.card F)
    (far : ((d+1 : ℕ) : ℝ) ≤ τ * Fintype.card F)
    (f : Vec F n → F) (a : Vec F n → F → Vec F n) (k : F → F)
    (ha : ∀ u i, Low D (fun t => a u t i)) (hk : Low D k)
    (r : S → F) (hr : Function.Injective r) (generic : ∀ s, k (r s) ≠ 0)
    (p : Tape F n → F → F → F) (rows : ∀ v s, Low d (p v (r s)))
    (col : ∀ v, Low (d*D) (fun t => p v t 0))
    (identity : ∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d →
      ∃ (h : ℕ → F) (R : MvPolynomial (Fin n) F), R.totalDegree ≤ I ∧
        (∀ c ∈ φ, ∃ x : Vec F n, MvPolynomial.eval x R = ClauseField.term h c) ∧
        ∀ v : Tape F n, (∀ t, k t = 0 → word P (a v.1 t) = p v t 0) →
          MvPolynomial.eval v.1 R = 0)
    (hrow : (d : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (hcol : ((d*D : ℕ) : ℝ) / Fintype.card S ≤ ε*τ^2/12)
    (hbad : (I : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (he : E ≤ ε/2 * Fintype.card (Seeds F n) * Fintype.card F) :
    (∑ v, ∑ s, ∑ z, hit (f (patch a k v (r s) z)) (p v (r s) z)) ≤
      ε * Fintype.card (Tape F n) * Fintype.card S * Fintype.card F := by
  classical
  refine le_trans (le_of_eq ?_) (patch_sound j ht test sep far f
    (fun u s => a u (r s)) (fun s => k (r s)) generic (fun v s => p v (r s))
    rows hr (fun _ => True) ?_ hrow hcol (exceptional_rate hbad) he)
  · simp [mass,patch]
  · intro g hg
    obtain ⟨P,hP,rfl⟩ := mem_code.mp (mem_filter.mp hg).1
    obtain ⟨h,R,hdeg,hcl,agree⟩ := identity P hP
    let bad := univ.filter (fun x : Vec F n => MvPolynomial.eval x R = 0)
    refine ⟨bad ×ˢ (univ : Finset (Seeds F n)),?_,?_⟩
    · rw [card_product,card_univ]
      exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le Fintype.card_pos).mpr
        (ClauseField.residual_bound no width h R hcl hdeg))
    · intro v _ hv
      have ne : ¬ ∀ t, k t = 0 → word P (a v.1 t) = p v t 0 :=
        fun e => hv (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,agree v e⟩,mem_univ _⟩)
      push Not at ne
      obtain ⟨t,ht,hn⟩ := ne
      exact node_diff ha hk v r P hP (p v) (rows v) (col v) ht hn

end General.Compressed.LineTest
