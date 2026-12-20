import HeavyLabels
import Fingerprint

/-! Mask the points explained by any heavy codeword. A single function
far from every codeword suffices. For polynomials one can use a monomial
of degree one above the tested degree. -/
namespace General.Compressed.LineTest
open Finset
variable {X V Z F : Type} [Fintype X] [Fintype V] [Fintype Z] [DecidableEq F]

noncomputable def hit (a b : F) : ℝ := if a = b then 1 else 0

noncomputable def score (f g : X → F) := ∑ x, hit (f x) (g x)

noncomputable def heavy (C : Finset (X → F)) (f : X → F) (τ : ℝ) :=
  C.filter fun g => τ * Fintype.card X ≤ score f g

theorem heavy_bound [Nonempty X] (C : Finset (X → F)) (f : X → F) {τ : ℝ} (ht : 0 < τ)
    (sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → score a b ≤ τ^2 / 2 * Fintype.card X) :
    ((heavy C f τ).card : ℝ) * τ^2 ≤ 2 := by
  classical
  refine Decoder.list_bound (heavy C f τ) (fun g x => hit (f x) (g x))
    (fun g x => by unfold hit; split <;> simp) _ ht
    (fun g hg => (mem_filter.mp hg).2) ?_
  intro a ha b hb h
  refine le_trans ?_ (sep _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 h)
  refine sum_le_sum fun x _ => ?_
  unfold hit
  split_ifs <;> grind

noncomputable def mask (S : Finset (X → F)) (f fallback : X → F) (x : X) :=
  if ∃ g ∈ S, f x = g x then fallback x else f x

theorem mask_lt (C : Finset (X → F)) (f fallback : X → F) (τ : ℝ)
    (far : ∀ g ∈ C, score fallback g ≤ τ * Fintype.card X)
    (g : X → F) (hg : g ∈ C) (ht : 0 < τ * Fintype.card X) :
    score (mask (heavy C f τ) f fallback) g < 2 * (τ * Fintype.card X) := by
  let S := heavy C f τ
  by_cases h : g ∈ S
  · have le : score (mask S f fallback) g ≤ score fallback g := by
      refine sum_le_sum fun x _ => ?_
      unfold mask
      split
      · exact le_rfl
      next h' =>
        have ne : f x ≠ g x := fun he => h' ⟨g,h,he⟩
        simp only [hit,ite_eq_right ne]
        split <;> norm_num
    exact (le.trans (far g hg)).trans_lt (by linarith)
  · have low : score f g < τ * Fintype.card X :=
      lt_of_not_ge fun H => h (mem_filter.mpr ⟨hg,H⟩)
    have le : score (mask S f fallback) g ≤ score f g + score fallback g := by
      unfold score
      rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      unfold mask hit
      split_ifs <;> norm_num
    exact le.trans_lt ((add_lt_add_of_lt_of_le low (far g hg)).trans_eq (two_mul _).symm)

/-- Only a weak low-degree test is needed here. There is no list or
pointwise assertion in the premise. -/
def Weak (C : Finset (X → F)) (atPoint : V → Z → X) (legal : (Z → F) → Prop)
    (τ E : ℝ) : Prop :=
  ∀ (f : X → F) (p : V → Z → F), (∀ v, legal (p v)) →
    E < ∑ v, ∑ z, hit (f (atPoint v z)) (p v z) →
    ∃ g ∈ C, 2 * (τ * Fintype.card X) ≤ score f g

theorem masked_bound [Nonempty X] {C : Finset (X → F)} {atPoint : V → Z → X}
    {legal : (Z → F) → Prop} {τ E : ℝ} (test : Weak C atPoint legal τ E) (ht : 0 < τ)
    (f fallback : X → F) (far : ∀ g ∈ C, score fallback g ≤ τ * Fintype.card X)
    (p : V → Z → F) (hp : ∀ v, legal (p v)) :
    ∑ v, ∑ z, hit (mask (heavy C f τ) f fallback (atPoint v z)) (p v z) ≤ E := by
  apply le_of_not_gt
  intro hi
  obtain ⟨g,hg,h⟩ := test _ _ hp hi
  exact (mask_lt C f fallback τ far g hg (by positivity)).not_ge h

end General.Compressed.LineTest
