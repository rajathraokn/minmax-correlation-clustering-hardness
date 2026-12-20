import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Deletion trees for the compressed star test (table-list lemma).
At a given scale we delete equally many coordinates along each branch.
The disjoint deletion blocks need not exhaust their parent. -/
namespace General.Compressed

abbrev Deletion (α : Type) (b : ℕ) := Finset α × (Fin (b+1) → Finset α)

variable {α : Type} {b : ℕ}

/-- A membership bit (or its complement) changes along at most one branch. -/
def Strong (t : Deletion α b) : Prop :=
  ∀ i j, i ≠ j → ∀ a, ¬ (a ∈ t.2 i ↔ a ∈ t.1) → (a ∈ t.2 j ↔ a ∈ t.1)

/-- The extra unit on the left pays for the next root when merging trees. -/
private def Tree (b d : ℕ) (X : Finset α) : Prop :=
  ∃ T : Finset (Deletion α b), T.card + 1 ≤ (b+1)^d ∧
    (∀ t ∈ T, Strong t) ∧
    ∀ active : Finset α → Prop, (∀ t ∈ T, active t.1 → ∃ i, active (t.2 i)) →
      active X → ∃ Y, Y ⊆ X ∧ Y.card ≤ b ∧ active Y

private theorem terminal (d : ℕ) {X : Finset α} (small : X.card ≤ b) : Tree b d X := by
  refine ⟨∅, ?_, by simp, fun _ _ hx => ⟨X, Finset.Subset.refl X, small, hx⟩⟩
  exact Nat.one_le_pow _ _ (by omega)

private theorem join {d : ℕ} (hb : 1 ≤ b) (X : Finset α) (Y : Fin (b+1) → Finset α)
    (strong : Strong (b := b) (X,Y)) (sub : ∀ i, Y i ⊆ X)
    (trees : ∀ i, Tree b d (Y i)) : Tree b (d+1) X := by
  classical
  unfold Tree at trees
  choose T size valid prop using trees
  let U := Finset.univ.biUnion T
  have inside {i} {t} (ht : t ∈ T i) : t ∈ U :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩
  refine ⟨insert (X,Y) U, ?_, ?_, ?_⟩
  · have hs : ∑ i, ((T i).card + 1) ≤ ∑ _i : Fin (b+1), (b+1)^d :=
      Finset.sum_le_sum (fun i _ => size i)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin] at hs
    change (∑ i, (T i).card) + (b+1)*1 ≤ (b+1)*((b+1)^d) at hs
    have hu : U.card ≤ ∑ i, (T i).card := Finset.card_biUnion_le
    have hi := Finset.card_insert_le (X,Y) U
    rw [Nat.pow_succ, Nat.mul_comm]
    omega
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | hu
    · exact strong
    · obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hu
      exact valid i t hi
  · intro active step hx
    obtain ⟨i,hi⟩ := step (X,Y) (Finset.mem_insert_self ..) hx
    obtain ⟨Z,hz,sz,act⟩ := prop i active
      (fun t ht => step t (Finset.mem_insert_of_mem (inside ht))) hi
    exact ⟨Z,hz.trans (sub i),sz,act⟩

/-- Inject a rectangle of coordinates into X. Each row is a deletion
block of q elements, and no two rows use the same coordinate. -/
private theorem split_blocks [DecidableEq α] (X : Finset α) {q : ℕ}
    (room : (b+1)*q ≤ X.card) :
    ∃ Y : Fin (b+1) → Finset α, Strong (b := b) (X,Y) ∧
      (∀ i, Y i ⊆ X) ∧ ∀ i, (Y i).card = X.card - q := by
  obtain ⟨e⟩ : Nonempty ((Fin (b+1) × Fin q) ↪ ↥X) :=
    Function.Embedding.nonempty_of_card_le (by simpa using room)
  let row (i : Fin (b+1)) (j : Fin q) := (e (i,j)).val
  have inj {i j u v} (h : row i u = row j v) : i = j ∧ u = v :=
    Prod.mk.inj (e.injective (Subtype.ext h))
  let B (i : Fin (b+1)) := Finset.univ.image (row i)
  have sub (i) : B i ⊆ X := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact (e (i,j)).property
  refine ⟨fun i => X \ B i, ?_, fun _ => Finset.sdiff_subset, ?_⟩
  · intro i j hij a ha
    have hai : a ∈ B i := by
      by_contra hn
      exact ha (by simp [hn])
    have haj : a ∉ B j := by
      intro hj
      obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hai
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hj
      exact hij (inj (hu.trans hv.symm)).1
    simp [haj]
  · intro i
    have h : Function.Injective (row i) := fun _ _ eq => (inj eq).2
    rw [Finset.card_sdiff_of_subset (sub i), Finset.card_image_of_injective _ h,
      Finset.card_univ, Fintype.card_fin]

/-- At scale n, use blocks of size max(1, floor(n/(b+1))).
After 2(b+1) levels this handles every set of size at most 2n. -/
private theorem double [DecidableEq α] {d n : ℕ} (hb : 1 ≤ b)
    (base : ∀ X : Finset α, X.card ≤ n → Tree b d X) :
    ∀ X : Finset α, X.card ≤ n*2 → Tree b (d + 2*(b+1)) X := by
  let q := max 1 (n / (b+1))
  have span : n ≤ 2*(b+1)*q := by
    have h₁ := Nat.mul_le_mul_left (b+1) (show n/(b+1) ≤ q from le_max_right ..)
    have h₂ := Nat.le_mul_of_pos_right (b+1) (show 1 ≤ q from le_max_left ..)
    have h₃ := Nat.div_add_mod n (b+1)
    have h₄ : n % (b+1) < b+1 := Nat.mod_lt n (Nat.succ_pos b)
    rw [Nat.mul_assoc]
    omega
  have levels (r : ℕ) : ∀ X : Finset α, X.card ≤ n + r*q → Tree b (d+r) X := by
    induction r with
    | zero => simpa using base
    | succ r ih =>
      intro X hx
      by_cases small : X.card ≤ b
      · exact terminal _ small
      by_cases done : X.card ≤ n
      · obtain ⟨T,sz,hs,hp⟩ := base X done
        exact ⟨T, sz.trans (Nat.pow_le_pow_right (by omega) (by omega)), hs, hp⟩
      have room : (b+1)*q ≤ X.card := by
        unfold q
        rcases le_total (n/(b+1)) 1 with h|h
        · rw [max_eq_left h, Nat.mul_one]
          omega
        · rw [max_eq_right h]
          exact (Nat.mul_div_le ..).trans (by omega)
      obtain ⟨Y,hs,hsub,sz⟩ := split_blocks X room
      refine join hb X Y hs hsub (fun i => ih (Y i) ?_)
      rw [sz]
      rw [Nat.succ_mul] at hx
      omega
  intro X hx
  exact levels (2*(b+1)) X (by omega)

/-- A family of strong tests forcing any active query down to an active
subset of size at most b. The same tests work for every activity predicate. -/
theorem deletion_tree [DecidableEq α] {m : ℕ} (hb : 1 ≤ b)
    (X : Finset α) (hX : X.card ≤ 2^m) :
    ∃ T : Finset (Deletion α b), T.card + 1 ≤ (b+1)^(2*(b+1)*m) ∧
      (∀ t ∈ T, Strong t) ∧
      ∀ active : Finset α → Prop, (∀ t ∈ T, active t.1 → ∃ i, active (t.2 i)) →
        active X → ∃ Y, Y ⊆ X ∧ Y.card ≤ b ∧ active Y := by
  change Tree b (2*(b+1)*m) X
  induction m generalizing X with
  | zero => exact terminal _ (hX.trans hb)
  | succ m ih =>
    rw [Nat.mul_succ]
    rw [Nat.pow_succ] at hX
    exact double hb ih X hX

end General.Compressed
