import Std

/-! Counting disagreements on a common list of vertices. -/
namespace Astra

variable {V : Type}

noncomputable def count (u : List V) (p : V → Prop) : Nat := by
  classical
  exact (u.filter (fun x => decide (p x))).length

def Diff (p q : V → Prop) (x : V) : Prop := ¬ (p x ↔ q x)

@[simp] theorem count_nil (p : V → Prop) : count [] p = 0 := rfl

theorem count_cons (x : V) (u : List V) (p : V → Prop) [Decidable (p x)] :
    count (x :: u) p = count u p + if p x then 1 else 0 := by
  classical
  by_cases hx : p x <;> simp [count, hx]

theorem count_diff_sub (u : List V) (p q : V → Prop) (h : ∀ x, q x → p x) :
    count u (Diff p q) + count u q = count u p := by
  classical
  induction u with
  | nil => rfl
  | cons x u ih =>
    simp only [count_cons]
    by_cases hq : q x
    · simp [Diff, hq, h x hq] at ih ⊢
      omega
    · by_cases hp : p x <;> simp [Diff, hq, hp] at ih ⊢ <;> omega

theorem count_le_diff (u : List V) (p q : V → Prop) :
    count u p ≤ count u (Diff p q) + count u q := by
  classical
  induction u with
  | nil => exact Nat.le_refl 0
  | cons x u ih =>
    simp only [count_cons]
    by_cases hp : p x <;> by_cases hq : q x <;>
      simp [Diff, hp, hq] at ih ⊢ <;> omega

/-- Each vertex belonging to only one neighborhood disagrees with the
common cluster on at least one of the two comparisons. -/
theorem overlap_bound (u : List V) (p q r : V → Prop) :
    count u p + count u q ≤ 2 * count u (fun x => p x ∧ q x) +
      count u (Diff p r) + count u (Diff q r) := by
  classical
  induction u with
  | nil => exact Nat.le_refl 0
  | cons x u ih =>
    simp only [count_cons]
    by_cases hp : p x <;> by_cases hq : q x <;> by_cases hr : r x <;>
      simp [Diff, hp, hq, hr] at ih ⊢ <;> omega

/-- Closed neighborhoods of size five within two errors of a single
cluster must have at least three vertices in common. -/
theorem close_overlap (u : List V) (p q r : V → Prop) (hp : count u p = 5)
    (hq : count u q = 5) (hpr : count u (Diff p r) ≤ 2)
    (hqr : count u (Diff q r) ≤ 2) : 3 ≤ count u (fun x => p x ∧ q x) := by
  have := overlap_bound u p q r
  omega

end Astra
