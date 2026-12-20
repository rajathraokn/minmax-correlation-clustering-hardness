import HeavyLabels

/-! A sufficient condition for the selector budget. This is a separate
hypothesis on the projection tests for each *shared* vertex. -/

namespace General.Compressed.Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

/-- A family of agreement events shared by all requests at a vertex.
Each dominates the corresponding row acceptance. Distinct heavy labels
must have small pairwise intersection. -/
def Separated {U : Type} (u : ℕ → D.Rows T → U)
    (ok : ℕ → Point → Bool) (τ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ q : ℕ → Cube n,
    ∃ hit : U → Cube n → Fin D.reads → ℝ,
      (∀ v a s, hit v a s = 0 ∨ hit v a s = 1) ∧
      (∀ e a, D.rowCost T (ok := ok) i q e a ∅ ≤ ∑ s, hit (u i e) a s) ∧
      ∀ v a b, τ * D.reads ≤ ∑ s, hit v a s → τ * D.reads ≤ ∑ s, hit v b s →
        a ≠ b → ∑ s, hit v a s * hit v b s ≤ τ ^ 2 / 2 * D.reads

theorem candidates_of_separated {U : Type} {u : ℕ → D.Rows T → U}
    {ok : ℕ → Point → Bool} {B : ℕ} {τ : ℝ} (pos : 0 < D.reads)
    (sep : D.Separated T u ok τ) (hp : 0 < τ) (fit : 2 ≤ B * τ ^ 2) :
    D.Candidates T u ok B τ := by
  classical
  intro i hi q
  obtain ⟨hit,hbit,dom,hpair⟩ := sep i hi q
  let A := fun v => univ.filter (fun a => τ * D.reads ≤ ∑ s, hit v a s)
  refine ⟨A, fun v => ?_, fun e a hn => ?_⟩
  · have : Nonempty (Fin D.reads) := ⟨⟨0,pos⟩⟩
    have mem (a) (ha : a ∈ A v) := (mem_filter.mp ha).2
    have h := list_bound (A v) (hit v) (hbit v) τ hp
      (fun a ha => by simpa only [Fintype.card_fin] using mem a ha)
      (fun a ha b hb hab => by
        simpa only [Fintype.card_fin] using hpair v a b (mem a ha) (mem b hb) hab)
    exact Nat.cast_le.mp (le_of_mul_le_mul_right (h.trans fit) (by positivity))
  · exact (dom e a).trans (le_of_not_ge (fun h => hn (mem_filter.mpr ⟨mem_univ _, h⟩)))

theorem selector_length {L t d : ℕ} (ht : 8 ≤ t) (hL : L ≤ t ^ d) :
    8 * t ^ 2 * L ≤ t ^ (d+3) := by
  calc 8 * t ^ 2 * L ≤ t * t ^ 2 * t ^ d :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hL
       _ = _ := by ring

theorem project_at_rate {U : Type} {u : ℕ → D.Rows T → U}
    {ok : ℕ → Point → Bool} {L t : ℕ} (ht : 0 < t) (pos : 0 < D.reads)
    (shared : D.SharedSound T u ok L (1 / (16 * (t : ℝ)^3)))
    (sep : D.Separated T u ok (1 / (2 * (t : ℝ)))) :
    D.ProjectSound T ok (8 * t ^ 2 * L) (1 / (t : ℝ)) := by
  have fit : (2 : ℝ) ≤ ((8 * t ^ 2 : ℕ) : ℝ) * (1 / (2 * (t : ℝ))) ^ 2 := by
    push_cast
    field_simp
    norm_num
  have cand := D.candidates_of_separated T pos sep (by positivity) fit
  have eq : ((8 * t ^ 2 : ℕ) : ℝ) * (1 / (16 * (t : ℝ)^3)) + 1 / (2 * (t : ℝ)) = 1 / t := by
    push_cast
    field_simp
    ring
  rw [← eq]
  exact D.project_of_shared T shared cand (by positivity) (by positivity)

end General.Compressed.Decoder
