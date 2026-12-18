import Mathlib.Data.Finset.Card
import Astra.Ordered

namespace Astra.Ordered

/-- Translate the predicate witness to the finite-set witness used by CSLib. -/
theorem exact_iff_finset (C : Family) :
    Exact C ↔ ∃ D : Finset (List Nat), (∀ s ∈ D, s ∈ C) ∧
      ∀ e ∈ C.flatten, (D.filter (e ∈ ·)).card = 1 := by
  classical
  constructor
  · rintro ⟨pick,h⟩
    refine ⟨C.toFinset.filter pick, fun s hs =>
      List.mem_toFinset.mp (Finset.mem_filter.mp hs).1, ?_⟩
    intro e he
    obtain ⟨s,hs,es,ps,uniq⟩ := h e he
    refine Finset.card_eq_one.mpr ⟨s,?_⟩
    ext t
    simp only [Finset.mem_filter, List.mem_toFinset, Finset.mem_singleton]
    exact ⟨fun ⟨⟨ht,pt⟩,et⟩ => uniq t ht et pt, by rintro rfl; exact ⟨⟨hs,ps⟩,es⟩⟩
  · rintro ⟨D,sub,h⟩
    refine ⟨(· ∈ D),fun e he => ?_⟩
    obtain ⟨s,hs⟩ := Finset.card_eq_one.mp (h e he)
    have mem (t : List Nat) : t ∈ D ∧ e ∈ t ↔ t = s := by
      simpa only [Finset.mem_filter, Finset.mem_singleton] using
        (show t ∈ D.filter (e ∈ ·) ↔ t ∈ ({s} : Finset (List Nat)) by rw [hs])
    obtain ⟨ds,es⟩ := (mem s).mpr rfl
    exact ⟨s,sub s ds,es,ds,fun t _ et dt => (mem t).mp ⟨dt,et⟩⟩

end Astra.Ordered
