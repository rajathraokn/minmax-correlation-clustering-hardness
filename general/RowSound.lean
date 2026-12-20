import DecoderTape

/-! Composition permits choosing the list after fixing both proof labelings. -/
namespace General.Compressed
namespace Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

def RowSound (ok : ℕ → Point → Bool) (L : ℕ) (δ : ℝ) : Prop := by
  classical
  exact ∀ i < T.tapes, ∀ q : ℕ → Cube n, ∀ x : ℕ → ℕ → Cube n, ∃ y : Fin L → Cube m,
    (∀ l, ok i (List.ofFn (y l)) = true) ∧
      (∑ r ∈ range D.coins, ∑ j ∈ range T.slots,
        if (D.decode (i,j) r (x r j) = none ∨ ∃ l, D.decode (i,j) r (x r j) = some (T.answer i j (y l))) then 0 else
          ∑ s ∈ range D.reads,
            if D.answer (i,j) r s (x r j) = q (D.query (i,j) r s) then (1:ℝ) else 0) ≤
        δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ)

theorem rows_of_tape {ok : ℕ → Point → Bool} {L : ℕ} {δ : ℝ}
    (h : D.TapeSound T ok L δ) : D.RowSound T ok L δ := by
  classical
  intro i hi q x
  obtain ⟨y, hy, hx⟩ := h i hi q
  exact ⟨y, hy, hx x⟩

open scoped Classical in
theorem rows_global {ok : ℕ → Point → Bool} {L : ℕ} {δ : ℝ}
    (h : D.RowSound T ok L δ) (p : ℕ → Cube n) (x : ℕ → ℕ × ℕ → Cube n) :
    ∃ V : Fin L → ℕ → Cube m, (∀ l, T.Accepting ok (V l)) ∧
      (∑ r ∈ range D.coins, ∑ z ∈ T.positions,
        if Covered T V z (D.decode z r (x r z)) then 0 else D.hits p z r (x r z)) ≤
        δ * ((D.coins * (T.tapes*T.slots) * D.reads : ℕ) : ℝ) := by
  classical
  unfold RowSound at h
  choose! y hy hx using fun i hi => h i hi (fun a => p (Nat.pair i a)) (fun r j => x r (i,j))
  refine ⟨fun l i => y i l, fun l i hi => hy i hi l, ?_⟩
  have key : ∀ i ∈ range T.tapes,
      (∑ r ∈ range D.coins, ∑ j ∈ range T.slots,
        if Covered T (fun l i => y i l) (i,j) (D.decode (i,j) r (x r (i,j))) then 0
        else D.hits p (i,j) r (x r (i,j))) ≤
        δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ) := by
    intro i hi
    refine le_trans (le_of_eq ?_) (hx i (mem_range.mp hi))
    refine sum_congr rfl fun r _ => sum_congr rfl fun j _ => ?_
    simp only [Covered,ViewTest.proposed,hits]
  calc (∑ r ∈ range D.coins, ∑ z ∈ T.positions,
        if Covered T (fun l i => y i l) z (D.decode z r (x r z)) then 0
        else D.hits p z r (x r z))
      = ∑ i ∈ range T.tapes, ∑ r ∈ range D.coins, ∑ j ∈ range T.slots,
        (if Covered T (fun l i => y i l) (i,j) (D.decode (i,j) r (x r (i,j))) then 0
        else D.hits p (i,j) r (x r (i,j))) := by
        unfold ViewTest.positions
        simp_rw [Finset.sum_product]
        exact Finset.sum_comm
    _ ≤ ∑ _i ∈ range T.tapes, δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ) :=
        sum_le_sum key
    _ = δ * ((D.coins * (T.tapes * T.slots) * D.reads : ℕ) : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast
        ring

end Decoder
end General.Compressed
