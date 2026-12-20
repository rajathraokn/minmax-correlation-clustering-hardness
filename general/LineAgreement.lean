import AnchorMass

/-! Any agreement on a charged local view either survives masking or
agrees with a heavy global polynomial. Charge the latter by counting
zeros on the whole two-parameter grid. -/
namespace General.Compressed.LineTest
open Finset
variable {X V Z S F : Type} [Fintype X] [Fintype V] [Fintype Z]
    [Fintype S] [DecidableEq F]

theorem hit_nonneg (a b : F) : 0 ≤ hit a b := by unfold hit; split <;> simp

omit [Fintype X] in
theorem charge (T : Finset (X → F)) (f fallback : X → F) (x : X) (a : F) :
    hit (f x) a ≤ hit (mask T f fallback x) a + ∑ g ∈ T, hit (g x) a := by
  by_cases h : ∃ g ∈ T, f x = g x
  · obtain ⟨g,hg,e⟩ := h
    rw [e]
    exact (single_le_sum (f := fun b : X → F => hit (b x) a) (fun b _ => hit_nonneg _ _) hg).trans
      (le_add_of_nonneg_left (hit_nonneg _ _))
  · simp only [mask,ite_eq_right h]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hit_nonneg _ _)

noncomputable def mass (active : V → Prop) (q : V → S → Z → X)
    (p : V → S → Z → F) (f : X → F) : ℝ := by
  classical
  exact ∑ v, if active v then ∑ s, ∑ z, hit (f (q v s z)) (p v s z) else 0

omit [Fintype X] in
theorem mass_le (T : Finset (X → F)) (f fallback : X → F)
    (active : V → Prop) (q : V → S → Z → X) (p : V → S → Z → F) :
    mass active q p f ≤
      (∑ v, ∑ s, ∑ z, hit (mask T f fallback (q v s z)) (p v s z)) +
      ∑ g ∈ T, mass active q p g := by
  classical
  unfold mass
  rw [sum_comm (s := T), ← sum_add_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases h : active v
  · simp only [ite_eq_left h]
    have b := sum_le_sum (s := univ) (fun s _ =>
      sum_le_sum (s := univ) (fun z _ => charge T f fallback (q v s z) (p v s z)))
    simp only [sum_add_distrib] at b
    refine b.trans (add_le_add le_rfl (le_of_eq ?_))
    simp_rw [sum_comm (t := T)]
  · simp only [ite_eq_right h,sum_const_zero,add_zero]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_nonneg _ _

/-- A common list chosen from the point word alone. The bound B is
unnormalized and covers one global candidate across all active tapes. -/
theorem agreement [Nonempty X] {C : Finset (X → F)} {atPoint : V → Z → X}
    {legal : (Z → F) → Prop} {τ E : ℝ} (test : Weak C atPoint legal τ E) (ht : 0 < τ)
    (f fallback : X → F) (far : ∀ g ∈ C, score fallback g ≤ τ * Fintype.card X)
    (shift : S → Equiv.Perm V) (p : V → S → Z → F) (hp : ∀ v s, legal (p v s))
    (active : V → Prop) (B : ℝ)
    (grid : ∀ g ∈ heavy C f τ, mass active (query atPoint shift) p g ≤ B) :
    mass active (query atPoint shift) p f ≤
      Fintype.card S * E + (heavy C f τ).card * B := by
  refine (mass_le (heavy C f τ) f fallback active _ p).trans
    (add_le_add (masked_total test ht f fallback far shift p hp) ?_)
  simpa using sum_le_sum grid

end General.Compressed.LineTest
