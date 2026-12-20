import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace General.Compressed

variable {α ι : Type} {b : ℕ}

def Apart (s : ι → Finset α) := ∀ i j, i ≠ j → Disjoint (s i) (s j)

/-- Either b+1 disjoint sets or a transversal of at most b² points.
We use this twice, first on bad translates, then on active inputs. -/
theorem hit [DecidableEq α] (I : Finset ι) (s : ι → Finset α)
    (size : ∀ i ∈ I, (s i).card ≤ b) (ne : ∀ i ∈ I, (s i).Nonempty)
    (pack : ∀ f : Fin (b+1) → ι, (∀ j, f j ∈ I) → ¬ Apart (s ∘ f)) :
    ∃ H : Finset α, H.card ≤ b*b ∧ ∀ i ∈ I, ¬ Disjoint (s i) H := by
  classical
  let ok (J : Finset ι) := ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (s i) (s j)
  let F := I.powerset.filter ok
  have empty : ∅ ∈ F := Finset.mem_filter.mpr ⟨by simp, by simp [ok]⟩
  obtain ⟨J,hJ,mx⟩ := Finset.exists_max_image F Finset.card ⟨_,empty⟩
  obtain ⟨sub,sep⟩ := Finset.mem_filter.mp hJ
  have inc := Finset.mem_powerset.mp sub
  have small : J.card ≤ b := by
    by_contra! h
    obtain ⟨e⟩ : Nonempty (Fin (b+1) ↪ ↥J) :=
      Function.Embedding.nonempty_of_card_le (by simp; omega)
    apply pack (fun i => (e i).val) (fun i => inc (e i).property)
    exact fun i j hij => sep _ (e i).property _ (e j).property
      (fun he => hij (e.injective (Subtype.ext he)))
  refine ⟨J.biUnion s, (Finset.card_biUnion_le_card_mul J s b
    fun i hi => size i (inc hi)).trans (Nat.mul_le_mul_right b small),?_⟩
  intro i hi dis
  have away (j) (hj : j ∈ J) : Disjoint (s i) (s j) :=
    dis.mono_right (Finset.subset_biUnion_of_mem s hj)
  have fresh : i ∉ J := by
    intro hm
    obtain ⟨a,ha⟩ := ne i hi
    exact Finset.disjoint_left.mp (away i hm) ha ha
  have add : insert i J ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hi inc),?_⟩
    intro x hx0 y hy0 hxy
    rcases Finset.mem_insert.mp hx0 with rfl|hx <;> rcases Finset.mem_insert.mp hy0 with rfl|hy
    · exact (hxy rfl).elim
    · exact away y hy
    · exact (away x hx).symm
    · exact sep x hx y hy hxy
  have h := mx _ add
  rw [Finset.card_insert_of_notMem fresh] at h
  omega

abbrev Probe (α : Type) (b : ℕ) := Finset α × (Fin (b+1) → Finset α)

def Legal (t : Probe α b) : Prop :=
  ∀ i j, i ≠ j → ∀ a, ¬ (a ∈ t.2 i ↔ a ∈ t.1) → (a ∈ t.2 j ↔ a ∈ t.1)

def Pass (A : Finset α → Prop) (t : Probe α b) : Prop :=
  ∃ i, A (t.2 i) ↔ A t.1

def NoPack (b : ℕ) (A : Finset α → Prop) :=
  ∀ s : Fin (b+1) → Finset α, (∀ i, (s i).card ≤ b) → (∀ i, A (s i)) → ¬ Apart s

def Separates (b : ℕ) (Y : Finset (Finset α)) :=
  ∀ P R : Finset α, P.card ≤ b*b → R.card ≤ b*b → Disjoint P R →
    ∃ y ∈ Y, P ⊆ y ∧ Disjoint R y

end General.Compressed
