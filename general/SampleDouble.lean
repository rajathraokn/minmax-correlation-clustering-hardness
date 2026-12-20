import EdgeAverage

namespace General.Compressed.Sampling
open Finset

/-- A uniform average of a `[0,1]`-valued function lies in `[0,1]`. -/
lemma avg_unit {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a ∧ f a ≤ 1) :
    0 ≤ (∑ a, f a) / (Fintype.card α : ℝ) ∧ (∑ a, f a) / (Fintype.card α : ℝ) ≤ 1 := by
  have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hs : ∑ a, f a ≤ Fintype.card α := by
    calc ∑ a, f a ≤ ∑ _a : α, (1 : ℝ) := Finset.sum_le_sum fun a _ => (hf a).2
      _ = Fintype.card α := by simp
  refine ⟨div_nonneg (Finset.sum_nonneg fun a _ => (hf a).1) hpos.le, ?_⟩
  calc (∑ a, f a) / (Fintype.card α : ℝ) ≤ (Fintype.card α : ℝ) / Fintype.card α := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = 1 := div_self hpos.ne'

/-- Pointwise `g ≤ h + t` passes to uniform averages. -/
lemma avg_mono_add {α : Type*} [Fintype α] [Nonempty α] (g h : α → ℝ) (t : ℝ)
    (hgh : ∀ a, g a ≤ h a + t) :
    (∑ a, g a) / (Fintype.card α : ℝ) ≤ (∑ a, h a) / (Fintype.card α : ℝ) + t := by
  have hne : (Fintype.card α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hs : ∑ a, g a ≤ ∑ a, h a + Fintype.card α * t := by
    calc ∑ a, g a ≤ ∑ a, (h a + t) := Finset.sum_le_sum fun a _ => hgh a
      _ = ∑ a, h a + Fintype.card α * t := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc (∑ a, g a) / (Fintype.card α : ℝ)
      ≤ (∑ a, h a + Fintype.card α * t) / Fintype.card α := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right hs (by positivity)
    _ = (∑ a, h a) / (Fintype.card α : ℝ) + t := by
        rw [add_div, mul_comm (Fintype.card α : ℝ) t, mul_div_assoc, div_self hne, mul_one]

/-- Composition estimate for two-stage sampling on a finite tree:
slot `i` uniform, center `b : B i` sampled by `σ i` from coins `C` (error `η`),
edge `a : A i b` sampled by `τ i b` from coins `D` (error `θ`).
The empirical average exceeds the ideal uniform average by at most `η + θ`. -/
theorem two_stage_composition
    {ι C D : Type*} [Fintype ι] [Nonempty ι]
    [Fintype C] [Nonempty C] [Fintype D] [Nonempty D]
    {B : ι → Type*} [∀ i, Fintype (B i)] [∀ i, Nonempty (B i)]
    {A : (i : ι) → B i → Type*} [∀ i b, Fintype (A i b)] [∀ i b, Nonempty (A i b)]
    (σ : (i : ι) → C → B i) (τ : (i : ι) → (b : B i) → D → A i b)
    (η θ : ℝ)
    (hσ : ∀ i (f : B i → ℝ), (∀ b, 0 ≤ f b ∧ f b ≤ 1) →
      (∑ c, f (σ i c)) / (Fintype.card C : ℝ)
        ≤ (∑ b, f b) / (Fintype.card (B i) : ℝ) + η)
    (hτ : ∀ i (b : B i) (f : A i b → ℝ), (∀ a, 0 ≤ f a ∧ f a ≤ 1) →
      (∑ d, f (τ i b d)) / (Fintype.card D : ℝ)
        ≤ (∑ a, f a) / (Fintype.card (A i b) : ℝ) + θ)
    (F : (i : ι) → (b : B i) → A i b → ℝ) (hF : ∀ i b a, 0 ≤ F i b a ∧ F i b a ≤ 1) :
    (∑ i, (∑ c, (∑ d, F i (σ i c) (τ i (σ i c) d)) / (Fintype.card D : ℝ))
        / (Fintype.card C : ℝ)) / (Fintype.card ι : ℝ)
      ≤ (∑ i, (∑ b, (∑ a, F i b a) / (Fintype.card (A i b) : ℝ))
        / (Fintype.card (B i) : ℝ)) / (Fintype.card ι : ℝ) + (η + θ) := by
  have key : ∀ i, (∑ c, (∑ d, F i (σ i c) (τ i (σ i c) d)) / (Fintype.card D : ℝ))
        / (Fintype.card C : ℝ)
      ≤ (∑ b, (∑ a, F i b a) / (Fintype.card (A i b) : ℝ)) / (Fintype.card (B i) : ℝ)
        + (η + θ) := by
    intro i
    have hg01 : ∀ b : B i, 0 ≤ (∑ d, F i b (τ i b d)) / (Fintype.card D : ℝ) ∧
        (∑ d, F i b (τ i b d)) / (Fintype.card D : ℝ) ≤ 1 :=
      fun b => avg_unit (fun d => F i b (τ i b d)) (fun d => hF i b (τ i b d))
    have h1 : (∑ c, (∑ d, F i (σ i c) (τ i (σ i c) d)) / (Fintype.card D : ℝ))
          / (Fintype.card C : ℝ)
        ≤ (∑ b, (∑ d, F i b (τ i b d)) / (Fintype.card D : ℝ))
          / (Fintype.card (B i) : ℝ) + η :=
      hσ i (fun b => (∑ d, F i b (τ i b d)) / (Fintype.card D : ℝ)) hg01
    have h2 : (∑ b, (∑ d, F i b (τ i b d)) / (Fintype.card D : ℝ))
          / (Fintype.card (B i) : ℝ)
        ≤ (∑ b, (∑ a, F i b a) / (Fintype.card (A i b) : ℝ))
          / (Fintype.card (B i) : ℝ) + θ :=
      avg_mono_add _ _ θ (fun b => hτ i b (F i b) (hF i b))
    linarith
  exact avg_mono_add _ _ (η + θ) key

end General.Compressed.Sampling
