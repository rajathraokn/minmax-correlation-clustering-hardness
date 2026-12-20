import Certificate
import CslibFrontier.Computability.PCP.Approximation.LabelCover

/-! Decode a Label Cover solution by trying a single pair of certificate
indices globally. Counting edge positions preserves parallel constraints. -/
namespace General
open Cslib.Complexity Cslib.PCP.Encoded

/-- Pad a certificate to a fixed number of coordinates. Extra coordinates
only strengthen the agreement hypothesis. -/
private theorem padded {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {R : ℕ} {f : (α → Bool) → Bool} (h : Star R f)
    (pin : ∀ b, f (fun _ => b) = b) (b : Bool) :
    ∃ p : Fin (R * R) → α, ∀ z : α → Bool, (∀ i, z (p i) = b) → f z = b := by
  obtain ⟨S, size, cert⟩ := h.certificate (fun _ => b)
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin (R * R)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using size)
  let d : Fin (R * R) → α := fun _ => Classical.arbitrary α
  refine ⟨Function.extend e Subtype.val d, fun z hz => (cert z ?_).trans (pin b)⟩
  intro a ha
  have he := hz (e ⟨a, ha⟩)
  rw [e.injective.extend_apply] at he
  exact he

theorem decode {β γ : Type} [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    [Nonempty β] [Nonempty γ] {R : ℕ} (hr : 0 < R)
    (G : Graph (β → γ)) (f : ℕ → (β → Bool) → Bool) (g : ℕ → (γ → Bool) → Bool)
    (hf : ∀ u, Star R (f u)) (hg : ∀ v, Star R (g v))
    (pf : ∀ u b, f u (fun _ => b) = b) (pg : ∀ v b, g v (fun _ => b) = b)
    (he : ∀ e ∈ G.edges, ∀ x : γ → Bool, f e.src (x ∘ e.constraint) = g e.dst x) :
    1 / ((R : ℝ) * R * (R * R)) ≤ 1 - (G.toGraph projectionEval).unsatVal := by
  classical
  have hr' : 1 ≤ (R : ℝ) := Nat.one_le_cast.mpr hr
  have h2 := one_le_mul_of_one_le_of_one_le hr' hr'
  have h4 := one_le_mul_of_one_le_of_one_le h2 h2
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one h4)]
  by_cases hempty : G.edges = []
  · have hs : (G.toGraph projectionEval).Satisfiable := by
      apply (satisfiable_toGraph_projectionEval_iff G).mpr
      exact ⟨fun _ => Classical.arbitrary β, fun _ => Classical.arbitrary γ, by simp [hempty]⟩
    rw [((G.toGraph projectionEval).unsatVal_eq_zero_iff).mpr hs, sub_zero, one_mul]
    exact h4
  choose l hl using fun u => padded (hf u) (pf u) false
  choose r hrgt using fun v => padded (hg v) (pg v) true
  let sat (k : Fin (R * R) × Fin (R * R)) := Finset.univ.filter fun i : Fin G.edges.length =>
    (G.edges.get i).constraint (l (G.edges.get i).src k.1) = r (G.edges.get i).dst k.2
  -- If two certificates miss each other after projection, the indicator
  -- of the right certificate forces the two edge outputs to differ.
  have cover : Finset.univ ⊆ Finset.univ.biUnion sat := by
    intro i _
    let e := G.edges.get i
    apply Finset.mem_biUnion.mpr
    by_contra miss
    let x (a : γ) := decide (∃ j, a = r e.dst j)
    have hfalse : f e.src (x ∘ e.constraint) = false := by
      apply hl
      intro a
      apply decide_eq_false
      rintro ⟨b, hb⟩
      exact miss ⟨(a, b), Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
    have htrue : g e.dst x = true :=
      hrgt _ _ (fun j => decide_eq_true ⟨j, rfl⟩)
    exact Bool.false_ne_true (hfalse.symm.trans ((he e (G.edges.get_mem i) x).trans htrue))
  have count : G.edges.length ≤ ∑ k, (sat k).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have pos : 0 < (G.edges.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hempty)
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one, ← mul_assoc, mul_comm _ ((R : ℝ) * R * (R * R))]
  calc
    _ ≤ ((∑ k, (sat k).card : ℕ) : ℝ) := Nat.cast_le.mpr count
    _ = ∑ k, ((sat k).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _k : Fin (R * R) × Fin (R * R),
        G.edges.length * (1 - (G.toGraph projectionEval).unsatVal) :=
      Finset.sum_le_sum fun k _ => card_filter_satisfies_le_mul_one_sub_unsatVal G
        (fun u => l u k.1) (fun v => r v k.2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      simp only [Nat.cast_mul]

end General
