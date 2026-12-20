import SampleDouble

/-! Marginal uniformity for a fixed rectangle of coins and reads.
Both moduli may vary. Each rounding costs at most 1/(16t²). -/
namespace General.Compressed.Sampling
open Finset

def budget (t n : ℕ) := 16 * t ^ 2 * n

theorem budget_pos {t n : ℕ} (ht : 0 < t) (hn : 0 < n) : 0 < budget t n := by
  unfold budget
  positivity

theorem width {t n k b : ℕ} (ht : 16 ≤ t) (h : n * k ≤ t ^ b) :
    budget t n * k ≤ t ^ (b+3) := by
  rw [budget, mul_assoc]
  calc 16 * t ^ 2 * (n*k) ≤ t * t ^ 2 * t ^ b :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) h
       _ = _ := by ring

theorem average_mod {t n D : ℕ} (ht : 0 < t) (hn : 0 < n) (le : n ≤ D)
    (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i ∧ b i ≤ 1) :
    (∑ s, b (modSampler n (budget t D) hn s)) / (budget t D : ℝ) ≤
      (∑ s, b s) / (n : ℝ) + 1 / (16 * (t : ℝ) ^ 2) := by
  have p := budget_pos ht (hn.trans_le le)
  apply (div_le_iff₀ (Nat.cast_pos.mpr p)).mpr
  refine (modSampler_bound _ _ hn b (fun i => (hb i).1) (fun i => (hb i).2)).trans ?_
  rw [add_mul, mul_comm _ (budget t D : ℝ)]
  apply add_le_add_right
  have eq : 1 / (16 * (t : ℝ)^2) * (budget t D : ℝ) = D := by
    unfold budget
    push_cast
    field_simp
  rw [eq]
  exact_mod_cast le

noncomputable def ideal {n : ℕ} (d : Fin n → ℕ) (e : ∀ i, Fin (d i) → ℕ)
    (f : ∀ i j, Fin (e i j) → ℝ) :=
  (∑ i, (∑ j, (∑ a, f i j a) / (e i j : ℝ)) / (d i : ℝ)) / (n : ℝ)

theorem rectangle {n D E t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (d : Fin n → ℕ) (e : ∀ i, Fin (d i) → ℕ)
    (hd : ∀ i, 0 < d i) (he : ∀ i j, 0 < e i j)
    (bd : ∀ i, d i ≤ D) (be : ∀ i j, e i j ≤ E)
    (f : ∀ i j, Fin (e i j) → ℝ) (hf : ∀ i j a, 0 ≤ f i j a ∧ f i j a ≤ 1)
    (herr : ideal d e f ≤ 1 / (8 * (t : ℝ)^2)) :
    (∑ i, ∑ r : Fin (budget t D), ∑ s : Fin (budget t E),
      let j := modSampler (d i) (budget t D) (hd i) r
      f i j (modSampler (e i j) (budget t E) (he i j) s)) ≤
      1 / (4 * (t : ℝ)^2) * ((budget t D * n * budget t E : ℕ) : ℝ) := by
  let i₀ : Fin n := ⟨0,hn⟩
  let j₀ : Fin (d i₀) := ⟨0,hd i₀⟩
  have hD := budget_pos ht ((hd i₀).trans_le (bd i₀))
  have hE := budget_pos ht ((he i₀ j₀).trans_le (be i₀ j₀))
  have : Nonempty (Fin n) := ⟨i₀⟩
  have : Nonempty (Fin (budget t D)) := ⟨⟨0,hD⟩⟩
  have : Nonempty (Fin (budget t E)) := ⟨⟨0,hE⟩⟩
  have : ∀ i, Nonempty (Fin (d i)) := fun i => ⟨⟨0,hd i⟩⟩
  have : ∀ i j, Nonempty (Fin (e i j)) := fun i j => ⟨⟨0,he i j⟩⟩
  have h := two_stage_composition (B := fun i => Fin (d i)) (A := fun i j => Fin (e i j))
    (fun i => modSampler _ (budget t D) (hd i)) (fun i j => modSampler _ (budget t E) (he i j))
    (1 / (16 * (t : ℝ)^2)) (1 / (16 * (t : ℝ)^2))
    (fun i g hg => by simpa only [Fintype.card_fin] using average_mod ht (hd i) (bd i) g hg)
    (fun i j g hg => by simpa only [Fintype.card_fin] using average_mod ht (he i j) (be i j) g hg)
    f hf
  simp only [Fintype.card_fin] at h
  have h' := h.trans (add_le_add_left herr _)
  have rate : 1 / (8 * (t : ℝ)^2) + (1 / (16 * (t : ℝ)^2) + 1 / (16 * (t : ℝ)^2)) =
      1 / (4 * (t : ℝ)^2) := by field_simp; ring
  rw [rate] at h'
  simp only [← sum_div] at h'
  rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)] at h'
  refine h'.trans (le_of_eq ?_)
  push_cast
  ring

end General.Compressed.Sampling
