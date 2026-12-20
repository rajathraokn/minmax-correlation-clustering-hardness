import LinePatch

/-! Count all parametrizations of a geometric line and choose the
one scoring highest. The reply polynomial may depend arbitrarily
on the parametrization. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] {n : ℕ}

/-- The parametrisation `(s, t) ↦ (p.1 + s • p.2, t • p.2)` of all pairs with the same support. -/
def lineParam (p : Seeds F n) (x : F × Fˣ) :
    Seeds F n :=
  (p.1 + x.1 • p.2, (x.2 : F) • p.2)

theorem nonzero_direction {c : F} (hc : c ≠ 0) {v : Fin n → F} (hv : v ≠ 0) :
    c • v ≠ 0 := by
  intro h
  apply hv
  calc v = c⁻¹ • (c • v) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    _ = 0 := by rw [h, smul_zero]

theorem cancel_coeff {v : Fin n → F} (hv : v ≠ 0) {a b : F}
    (h : a • v = b • v) : a = b := by
  by_contra hab
  apply nonzero_direction (sub_ne_zero.mpr hab) hv
  rw [sub_smul, h, sub_self]

theorem lineParam_injective (p : Seeds F n) (hp : p.2 ≠ 0) :
    Function.Injective (lineParam p) := by
  rintro ⟨s, t⟩ ⟨s', t'⟩ h
  simp only [lineParam, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hs : s = s' := cancel_coeff hp (add_left_cancel h1)
  have ht : t = t' := Units.ext (cancel_coeff hp h2)
  rw [hs, ht]

variable [Fintype F] [DecidableEq F]
open Classical in
theorem card_same_support (p : Seeds F n) (hp : p.2 ≠ 0) :
    (univ.filter (fun q : Seeds F n =>
        q.2 ≠ 0 ∧ Set.range (line q) = Set.range (line p))).card
      = Fintype.card F * (Fintype.card F - 1) := by
  calc _ = (univ.image (lineParam p)).card := by
        congr 1
        ext q
        rw [mem_filter, mem_image]
        constructor
        · -- surjectivity: use q.1 = line q 0 and q.1 + q.2 = line q 1
          rintro ⟨-, hq, hr⟩
          have h0 : q.1 ∈ Set.range (line q) := ⟨0, by simp [line]⟩
          have h1 : q.1 + q.2 ∈ Set.range (line q) := ⟨1, by simp [line]⟩
          rw [hr] at h0 h1
          obtain ⟨s, hs⟩ := h0
          obtain ⟨u, hu⟩ := h1
          have h2 : q.2 = (u - s) • p.2 := by
            calc q.2 = (q.1 + q.2) - q.1 := by simp
              _ = line p u - line p s := by rw [hu, hs]
              _ = (u - s) • p.2 := by simp [line, sub_smul]
          have hne : u - s ≠ 0 := by
            intro h
            rw [h, zero_smul] at h2
            exact hq h2
          refine ⟨(s, Units.mk0 (u - s) hne), mem_univ _, ?_⟩
          simp only [lineParam, Units.val_mk0]
          rw [← h2]
          exact Prod.ext hs rfl
        · -- every image point has nonzero direction and the same support
          rintro ⟨⟨s, t⟩, -, rfl⟩
          refine ⟨mem_univ _, ?_, ?_⟩
          · exact nonzero_direction t.ne_zero hp
          · ext x
            constructor
            · rintro ⟨z, rfl⟩
              refine ⟨s + z * (t : F), ?_⟩
              simp only [line, lineParam, add_smul, smul_smul, add_assoc]
            · rintro ⟨z, rfl⟩
              refine ⟨(z - s) * (t : F)⁻¹, ?_⟩
              simp only [line, lineParam]
              rw [smul_smul, mul_assoc, inv_mul_cancel₀ t.ne_zero, mul_one, sub_smul]
              rw [add_assoc,add_sub_cancel]
    _ = Fintype.card F * (Fintype.card F - 1) := by
        rw [card_image_of_injective _ (lineParam_injective p hp), card_univ,
          Fintype.card_prod, Fintype.card_units]



open Classical in
/-- For each `y` in the image, pick an `M`-maximal element of the fiber over `y`. -/
theorem exists_fiber_argmax {α β : Type*} [Nonempty α]
    (s : Finset α) (M : α → ℝ) (p : α → β) :
    ∃ f : β → α, (∀ y ∈ s.image p, f y ∈ s ∧ p (f y) = y) ∧
      ∀ x ∈ s, M x ≤ M (f (p x)) := by
  have key : ∀ y, ∃ x, y ∈ s.image p →
      x ∈ s ∧ p x = y ∧ ∀ x' ∈ s, p x' = y → M x' ≤ M x := by
    intro y
    by_cases hy : y ∈ s.image p
    · obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨x, hx, hmax⟩ := (s.filter (fun x => p x = p x₀)).exists_max_image M
        ⟨x₀, Finset.mem_filter.2 ⟨hx₀, rfl⟩⟩
      rw [Finset.mem_filter] at hx
      exact ⟨x, fun _ => ⟨hx.1, hx.2, fun x' hx' hp =>
        hmax x' (Finset.mem_filter.2 ⟨hx', hp⟩)⟩⟩
    · exact ⟨Classical.choice ‹Nonempty α›, fun h => absurd h hy⟩
  choose f hf using key
  exact ⟨f, fun y hy => ⟨(hf y hy).1, (hf y hy).2.1⟩,
    fun x hx => (hf (p x) (Finset.mem_image_of_mem p hx)).2.2 x hx rfl⟩

open Classical in
/-- If every fiber has `k` elements, the total is bounded by `k` times the sum of fiber maxima. -/
theorem sum_le_card_mul_sum_max {α β : Type*} [Nonempty α]
    (s : Finset α) (M : α → ℝ) (p : α → β) (k : ℕ)
    (hk : ∀ y ∈ s.image p, (s.filter (fun x => p x = y)).card = k) :
    ∃ f : β → α, (∀ y ∈ s.image p, f y ∈ s ∧ p (f y) = y) ∧
      ∑ x ∈ s, M x ≤ (k : ℝ) * ∑ y ∈ s.image p, M (f y) := by
  obtain ⟨f, hf, hmax⟩ := exists_fiber_argmax s M p
  refine ⟨f, hf, ?_⟩
  calc ∑ x ∈ s, M x
      = ∑ y ∈ s.image p, ∑ x ∈ s.filter (fun x => p x = y), M x :=
        (Finset.sum_fiberwise_of_maps_to (g := p) (fun x hx => Finset.mem_image_of_mem p hx) M).symm
    _ ≤ ∑ y ∈ s.image p, ∑ x ∈ s.filter (fun x => p x = y), M (f y) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun x hx => by
          obtain ⟨hxs, rfl⟩ := Finset.mem_filter.1 hx
          exact hmax x hxs
    _ = ∑ y ∈ s.image p, (k : ℝ) * M (f y) :=
        Finset.sum_congr rfl fun y hy => by
          rw [Finset.sum_const, hk y hy, nsmul_eq_mul]
    _ = (k : ℝ) * ∑ y ∈ s.image p, M (f y) := by
        rw [Finset.mul_sum]

end General.Compressed.LineTest
