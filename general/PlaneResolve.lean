import PlaneParam

namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

theorem resolve_line (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    {t β : ℝ} (ht : 0 < t) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (deg : (d : ℝ) < t * Fintype.card F) (rate : 2*(d : ℝ) ≤ β * Fintype.card F * t^2)
    (u : Seeds F n) :
    ∃ B : Finset F, (B.card : ℝ) ≤ β * Fintype.card F ∧
      ∀ z ∉ B, ∀ P : F → F, Low d P → t * Fintype.card F ≤ score (f ∘ line u) P →
      f (line u z) = P z → ∀ r, correct d t f v (line u z) (line u r) = P r := by
  by_cases hu : u.2 = 0
  · refine ⟨∅,by simp; positivity,fun z _ P hp h _ r => ?_⟩
    simp only [line,hu,smul_zero,add_zero,Function.comp_def] at h ⊢
    rw [← on_constant deg _ hp h]
    simp [correct]
  let L := support u
  have hL : L ∈ lines F n := mem_image.mpr
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  have h := (hv L hL).2
  obtain ⟨e,_,he,eq⟩ := align hu h.symm
  let C := candidates d t (f ∘ line (v L))
  refine ⟨(conflicts C).image e.symm,?_,fun z hz P hp good hitAt r => ?_⟩
  · rw [card_image_of_injective _ e.symm.injective]
    exact few_conflicts _ ht hb' rate
  have hs : P ∘ e.symm ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _,hp.change he,?_⟩
    unfold score
    rw [← Equiv.sum_comp e]
    simpa only [score,Function.comp_apply,eq,Equiv.symm_apply_apply] using good
  have ne : e z ∉ conflicts C := fun a => hz (mem_image.mpr ⟨e z,a,e.symm_apply_apply z⟩)
  have heq : f (line (v L) (e z)) = (P ∘ e.symm) (e z) := by simpa [eq] using hitAt
  simpa only [eq,Function.comp_apply,Equiv.symm_apply_apply] using
    correct_at t f v (mem_filter.mp (hv L hL).1).2 h (e z) hs heq ne (e r)

end General.Compressed.LineTest
