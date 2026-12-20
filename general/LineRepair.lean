import LineRecovery

/-! Isolate the global correction lemma. The loss of the repeated
center is explicit and independent of the distance to the code. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def Repair (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (t ε : ℝ) : Prop :=
  ∀ (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n) (p : Set (Vec F n) → F → F),
    (∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L) →
    (∀ L ∈ lines F n, Low d (p L)) →
    ε * Fintype.card (Vec F n) ≤ ((anchors f v p d t ε).card : ℝ) →
    ∃ x ∈ anchors f v p d t ε, ∃ g ∈ code F n d,
      (1-ε^2/2) * Fintype.card (Vec F n) ≤ score (correct d t f v x) g

omit [Field F] [Fintype F] in
theorem score_triangle {X : Type} [Fintype X] (f u g : X → F) :
    score f u + score u g ≤ Fintype.card X + score f g := by
  have b : ∑ x, (hit (f x) (u x) + hit (u x) (g x)) ≤
      ∑ x, (1 + hit (f x) (g x)) := by
    refine sum_le_sum fun x _ => ?_
    unfold hit
    split_ifs <;> norm_num
    grind
  simpa [sum_add_distrib,score] using b

theorem geometric_of_repair {t ε τ δ : ℝ} (ne : (univ.erase (0 : Vec F n)).Nonempty)
    (ht : 0 < t) (te : t ≤ ε) (le : ε ≤ 1) (small : 2*ε^2 ≤ 1)
    (rate : 2*(d : ℝ) ≤ ε * Fintype.card F * t^2)
    (bias : 1 / (Fintype.card F : ℝ) ≤ ε^2/2)
    (sound : 2*τ ≤ ε^2) (mass : 5*ε ≤ δ)
    (repair : Repair F n d t ε) : Geometric F n d τ δ := by
  intro f v p hv hp h
  have high := anchors_large f v p hv ht (ht.le.trans te) le rate
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right mass
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)).trans h.le) ne
  obtain ⟨x,hx,g,hg,close⟩ := repair f v p hv hp high
  refine ⟨g,hg,?_⟩
  have b := anchor_agreement f v p hv hp te (ht.le.trans te) small hx
  have pos := Nat.cast_nonneg (α := ℝ) (Fintype.card (Vec F n))
  linarith only [close,b,score_triangle f (correct d t f v x) g,
    mul_le_mul_of_nonneg_right bias pos,mul_le_mul_of_nonneg_right sound pos]

end General.Compressed.LineTest
