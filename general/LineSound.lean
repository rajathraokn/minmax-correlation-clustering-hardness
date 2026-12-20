import LineGrid

/-! For every heavy global word, either the identity check at the
constraint point is exceptional or a charged view has a nonzero
difference column. A decoded symbol outside the common list is another
way to witness the same nonzero column. -/
namespace General.Compressed.LineTest
open Finset
variable {X V S F : Type} [Fintype V] [Fintype S]
    [Field F] [Fintype F] [DecidableEq F]

noncomputable def gridCost (V S F : Type) [Fintype V] [Fintype S] [Fintype F] (d D H : ℕ) : ℝ :=
  Fintype.card V * ((Fintype.card S : ℝ)*d + (D : ℝ)*Fintype.card F) +
    (H : ℝ) * ((Fintype.card S : ℝ) * Fintype.card F)

theorem grid_mass {r : S → F} (hr : Function.Injective r) {d D H : ℕ}
    (active : V → Prop) (q : V → S → F → X) (p : V → S → F → F) (g : X → F)
    (bad : Finset V) (small : bad.card ≤ H)
    (diff : ∀ v, active v → v ∉ bad →
      GridDiff r d D (fun s z => g (q v s z)) (p v)) :
    mass active q p g ≤ gridCost V S F d D H := by
  classical
  let A := (Fintype.card S : ℝ)*d + (D : ℝ)*Fintype.card F
  let B := (Fintype.card S : ℝ) * Fintype.card F
  have ha : 0 ≤ A := by unfold A; positivity
  have hb : 0 ≤ B := by unfold B; positivity
  unfold mass
  refine le_trans (b := ∑ v, (A + if v ∈ bad then B else 0)) ?_ ?_
  · refine sum_le_sum fun v _ => ?_
    by_cases h : active v
    · simp only [ite_eq_left h]
      split
      · refine le_trans ?_ (le_add_of_nonneg_left ha)
        simpa [B] using sum_le_sum (s := univ)
          (fun s _ => hit_sum (fun z => g (q v s z)) (p v s))
      next hv => exact (grid_bound hr (diff v h hv)).trans (le_add_of_nonneg_right le_rfl)
    · simp only [ite_eq_right h]
      split <;> positivity
  · rw [sum_add_distrib, ← sum_filter]
    simp only [sum_const,nsmul_eq_mul,card_univ,filter_mem_eq_inter,univ_inter]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast small) hb)

variable [Fintype X] [Nonempty X]

theorem sound {C : Finset (X → F)} {atPoint : V → F → X}
    {legal : (F → F) → Prop} {τ E : ℝ} (test : Weak C atPoint legal τ E) (ht : 0 < τ)
    (sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → score a b ≤ τ^2 / 2 * Fintype.card X)
    (f fallback : X → F) (far : ∀ g ∈ C, score fallback g ≤ τ * Fintype.card X)
    (shift : S → Equiv.Perm V) (p : V → S → F → F) (hp : ∀ v s, legal (p v s))
    {r : S → F} (hr : Function.Injective r) {d D H : ℕ} (active : V → Prop)
    (diff : ∀ g ∈ heavy C f τ, ∃ bad : Finset V, bad.card ≤ H ∧
      ∀ v, active v → v ∉ bad →
        GridDiff r d D (fun s z => g (query atPoint shift v s z)) (p v)) :
    mass active (query atPoint shift) p f ≤
      Fintype.card S * E + 2 / τ^2 * gridCost V S F d D H := by
  have card : ((heavy C f τ).card : ℝ) ≤ 2 / τ^2 :=
    (le_div_iff₀ (by positivity)).mpr (heavy_bound C f ht sep)
  refine (agreement test ht f fallback far shift p hp active (gridCost V S F d D H)
    ?_).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right card ?_))
  · intro g hg
    obtain ⟨bad,small,h⟩ := diff g hg
    exact grid_mass hr active _ p g bad small h
  · unfold gridCost
    positivity

end General.Compressed.LineTest
