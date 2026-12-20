import LocalCircuit

/-! Transport lists of satisfying circuit inputs to lists of accepting
views. Multiple inputs can give the same view. The conversion never
increases list size or changes the probability space. -/
namespace General.Compressed.Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)
    {ok : ℕ → Point → Bool} {w : ℕ} {c : ℕ → NandCode}

theorem projectYes_of_circuit {b : ℕ}
    (spec : ∀ i < T.tapes, NandCode.Recognizes (c i) w T ok i)
    (yes : ∀ i < T.tapes, ∀ y : NandCode.Solution (c i),
      ∃ (q : ℕ → Cube n) (x : ℕ → ℕ → Cube n),
        ∀ j < T.slots, ∀ r < D.coins, Short b (x r j) ∧ ∀ s < D.reads,
          D.project (i,j) r s (x r j) (q (D.query (i,j) r s)) =
            some (NandCode.symbol w y j)) : D.ProjectYes T ok b := by
  intro i hi y
  obtain ⟨v,hv⟩ := (spec i hi).forward y
  obtain ⟨q,x,hx⟩ := yes i hi v
  refine ⟨q,x, fun j hj r hr => ?_⟩
  rw [← hv j hj]
  exact hx j hj r hr

open scoped Classical in
theorem projectSound_of_circuit {L : ℕ} {δ : ℝ}
    (spec : ∀ i < T.tapes, NandCode.Recognizes (c i) w T ok i)
    (sound : ∀ i < T.tapes, ∀ q : ℕ → Cube n, ∀ x : ℕ → ℕ → Cube n,
      ∃ S : Finset (NandCode.Solution (c i)), S.card ≤ L ∧
        (∑ j ∈ range T.slots, ∑ r ∈ range D.coins, ∑ s ∈ range D.reads,
          let out := D.project (i,j) r s (x r j) (q (D.query (i,j) r s))
          if out = none ∨ ∃ y ∈ S, out = some (NandCode.symbol w y j)
            then (0 : ℝ) else 1) ≤ δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ)) :
    D.ProjectSound T ok L δ := by
  classical
  intro i hi q x
  obtain ⟨S,hs,hb⟩ := sound i hi q x
  choose v hv using (spec i hi).backward
  refine ⟨S.image v, card_image_le.trans hs, le_trans ?_ hb⟩
  refine sum_le_sum fun j hj => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
  unfold miss
  dsimp only
  split
  · split <;> norm_num
  next hmiss =>
    split
    next hc =>
      exfalso
      apply hmiss
      rcases hc with h0 | ⟨y,hy,hy'⟩
      · exact Or.inl h0
      · exact Or.inr ⟨v y, mem_image_of_mem v hy, hy'.trans
          (congrArg some (hv y j (mem_range.mp hj)))⟩
    · exact le_rfl

end General.Compressed.Decoder
