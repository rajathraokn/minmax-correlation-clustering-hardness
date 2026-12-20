import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-! Small certificates for the weak Boolean star test. -/
namespace General

variable {α : Type} [Fintype α] [DecidableEq α] {R : ℕ}

def Star (R : ℕ) (f : (α → Bool) → Bool) : Prop :=
  ∀ (x : α → Bool) (y : Fin (R+1) → α → Bool),
    (∀ i j, i ≠ j → ∀ a, y i a ≠ x a → y j a = x a) → ∃ i, f (y i) = f x

private def diff (x y : α → Bool) : Finset α :=
  Finset.univ.filter fun a => y a ≠ x a

omit [DecidableEq α] in
@[simp] private theorem mem_diff {x y : α → Bool} {a : α} :
    a ∈ diff x y ↔ y a ≠ x a := by simp [diff]

/-- Minimize the number of changes among witnesses that avoid the protected
coordinates. Restoring any one changed bit now changes the output. -/
private theorem small_witness {f : (α → Bool) → Bool} (h : Star R f)
    (x : α → Bool) (S : Finset α)
    (bad : ∃ z, (∀ a ∈ S, z a = x a) ∧ f z ≠ f x) :
    ∃ y, (∀ a ∈ S, y a = x a) ∧ f y ≠ f x ∧ (diff x y).card ≤ R := by
  classical
  let T := Finset.univ.filter fun z => (∀ a ∈ S, z a = x a) ∧ f z ≠ f x
  have ne : T.Nonempty := by
    obtain ⟨z, hz⟩ := bad
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩⟩
  obtain ⟨y, hy, best⟩ := T.exists_min_image (fun z => (diff x z).card) ne
  obtain ⟨agree, change⟩ := (Finset.mem_filter.mp hy).2
  refine ⟨y, agree, change, ?_⟩
  by_contra! hbig
  obtain ⟨e⟩ : Nonempty (Fin (R+1) ↪ ↥(diff x y)) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_fin]
      exact hbig)
  let restore (i : Fin (R+1)) (a : α) := if a = (e i).val then x a else y a
  obtain ⟨i, hi⟩ := h y restore (by
    intro i j hij a ha
    by_cases hai : a = (e i).val
    · have haj : a ≠ (e j).val :=
        fun eq => hij (e.injective (Subtype.ext (hai.symm.trans eq)))
      simp [restore, haj]
    · exact (ha (by simp [restore, hai])).elim)
  have ht : restore i ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hi ▸ change⟩
    intro a ha
    simp [restore, agree a ha]
  have sub : diff x (restore i) ⊆ diff x y := by
    intro a ha
    exact mem_diff.mpr fun eq => mem_diff.mp ha (by simp [restore, eq])
  have lt : diff x (restore i) ⊂ diff x y :=
    (Finset.ssubset_iff_of_subset sub).mpr ⟨_, (e i).property, by simp [restore]⟩
  exact (not_lt_of_ge (best _ ht)) (Finset.card_lt_card lt)

/-- Unless some set of at most R² coordinates certifies the value, greedily
construct R+1 disjoint changes of the output, contradicting the star test. -/
theorem Star.certificate {f : (α → Bool) → Bool} (h : Star R f) (x : α → Bool) :
    ∃ S : Finset α, S.card ≤ R*R ∧
      ∀ z : α → Bool, (∀ a ∈ S, z a = x a) → f z = f x := by
  by_contra! bad
  have pack (k : ℕ) (hk : k ≤ R + 1) :
      ∃ (S : Finset α) (y : Fin k → α → Bool), S.card ≤ k * R ∧
        (∀ i, f (y i) ≠ f x) ∧
        (∀ i a, y i a ≠ x a → a ∈ S) ∧
        (∀ i j, i ≠ j → ∀ a, y i a ≠ x a → y j a = x a) := by
    induction k with
    | zero =>
      refine ⟨∅, Fin.elim0, by simp, ?_, ?_, ?_⟩ <;> intro i <;> exact Fin.elim0 i
    | succ k ih =>
      have hk' : k ≤ R := Nat.le_of_succ_le_succ hk
      obtain ⟨S, y, card, change, cover, sep⟩ := ih (by omega)
      obtain ⟨z, agree, hz, size⟩ := small_witness h x S
        (bad S (card.trans (Nat.mul_le_mul_right R hk')))
      refine ⟨S ∪ diff x z, Fin.cases z y, ?_, ?_, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact (Finset.card_union_le ..).trans (Nat.add_le_add card size)
      · intro i
        cases i using Fin.cases with
        | zero => exact hz
        | succ i => exact change i
      · intro i a ha
        cases i using Fin.cases with
        | zero => exact Finset.mem_union_right _ (mem_diff.mpr ha)
        | succ i => exact Finset.mem_union_left _ (cover i a ha)
      · intro i j hij a ha
        cases i using Fin.cases <;> cases j using Fin.cases
        · exact (hij rfl).elim
        · rename_i j
          by_contra hn
          exact ha (agree a (cover j a hn))
        · rename_i i
          exact agree a (cover i a ha)
        · rename_i i j
          exact sep i j (fun e => hij (congrArg Fin.succ e)) a ha
  obtain ⟨_, y, _, change, _, sep⟩ := pack (R + 1) le_rfl
  obtain ⟨i, hi⟩ := h x y sep
  exact change i hi

end General
