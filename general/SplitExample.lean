import Projection

/-! Splitting a left vertex by requested index can turn zero list error
into error at least (n-L)/n. The right alphabet is a singleton. -/
namespace General.Compressed.SplitExample
open Finset
open scoped Classical

/-- Valid words: constant functions. -/
abbrev IsValid {ι α : Type*} (w : ι → α) : Prop := ∃ c : α, w = fun _ => c

/-- The two-query projection decoder: it reads the left label and the (singleton)
right label and outputs the left label. -/
def decode {α : Type*} (left : α) (_right : Unit) : α := left

/-- Index `i` is covered by the list `W` under the (index-dependent) left label
choice `f`. -/
abbrev Covered {n : ℕ} (f : Fin n → Fin n) (W : Finset (Fin n → Fin n))
    (i : Fin n) : Prop :=
  ∃ w ∈ W, decode (f i) () = w i

/-- For every fixed left label, one valid word covers all `n` indices. -/
theorem general_fixed_label_covered (n : ℕ) (b : Fin n) :
    ∃ w : Fin n → Fin n, IsValid w ∧ ∀ i : Fin n, decode b () = w i :=
  ⟨fun _ => b, ⟨b, rfl⟩, fun _ => rfl⟩

/-- General result: with `n` indices, left alphabet of size `n`, and any list
of at most `L` valid words, the index-dependent choice `i ↦ i` leaves at least
`n - L` indices uncovered. -/
theorem general_uncovered (n L : ℕ) :
    ∃ f : Fin n → Fin n, ∀ W : Finset (Fin n → Fin n), W.card ≤ L →
      (∀ w ∈ W, IsValid w) →
      n - L ≤ (univ.filter (fun i => ¬ Covered f W i)).card := by
  refine ⟨fun i => i, ?_⟩
  intro W hW hv
  have hinj : Function.Injective (fun i : Fin n => (fun _ : Fin n => i)) := by
    intro a b hab
    exact congrFun hab a
  -- the covered indices inject (via `Finset.image`) into the list `W`
  have hsub : (univ.filter (fun i => Covered (fun i : Fin n => i) W i)).image
      (fun i : Fin n => (fun _ : Fin n => i)) ⊆ W := by
    intro w hw
    rw [mem_image] at hw
    obtain ⟨i, hi, rfl⟩ := hw
    rw [mem_filter] at hi
    obtain ⟨-, hcov⟩ := hi
    obtain ⟨w', hw', hwi⟩ := hcov
    obtain ⟨c, hc⟩ := hv w' hw'
    subst hc
    have hci : c = i := hwi.symm
    subst hci
    exact hw'
  have hC : (univ.filter (fun i => Covered (fun i : Fin n => i) W i)).card ≤ L := by
    calc (univ.filter (fun i => Covered (fun i : Fin n => i) W i)).card
        = ((univ.filter (fun i => Covered (fun i : Fin n => i) W i)).image
            (fun i : Fin n => (fun _ : Fin n => i))).card :=
          (card_image_of_injective _ hinj).symm
      _ ≤ W.card := card_le_card hsub
      _ ≤ L := hW
  have count := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => Covered (fun j => j) W i)
  rw [card_univ, Fintype.card_fin] at count
  omega

end General.Compressed.SplitExample
