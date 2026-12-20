import DecodePorts
import DecodeSound
import BitTable

/-! Transfer per-request field agreement to the decoder's occurrence
count. The decoded right word is common to all requests. A mismatch
can only lose hits, including for noncanonical labels. -/
namespace General.Compressed.Decoder
open Finset NandCode ClauseField.Layout

variable {m n w R k : ℕ} (D : Decoder m n) (T : ViewTest m)
  {ok : ℕ → Point → Bool} {c : ℕ → NandCode}

open scoped Classical in
theorem project_of_blocks {L : ℕ} {δ : ℝ} (hr : 0 < R)
    (spec : ∀ i < T.tapes, Witness (c i) w R k T ok i)
    (sound : ∀ i < T.tapes, ∀ q : ℕ → Cube n, ∀ x : ℕ → ℕ → Cube n,
      ∃ B : Finset (ClauseField.Solution (formula (c i))), B.card ≤ L ∧
        ∀ j < T.slots, ∃ y : ℕ → Option (Cube w),
          (∀ v < D.coins, D.decode (i,j) v (x v j) = (y v).map (extendBits m)) ∧
          (∑ v ∈ range D.coins, if LineTest.Misses (outputBits (NandCode.request w R j)) B (y v)
            then ∑ s ∈ range D.reads, if D.answer (i,j) v s (x v j) = q (D.query (i,j) v s)
              then (1:ℝ) else 0 else 0) ≤
            δ * D.coins * D.reads) :
    D.ProjectSound T ok L δ := by
  classical
  intro i hi q x
  obtain ⟨B,hB,h⟩ := sound i hi q x
  choose view eq using (spec i hi).recover_view hr
  refine ⟨B.image view,card_image_le.trans hB,?_⟩
  have bound (j) (hj : j ∈ range T.slots) :
      (∑ v ∈ range D.coins, ∑ s ∈ range D.reads,
        miss T j (B.image view) (D.project (i,j) v s (x v j) (q (D.query (i,j) v s)))) ≤
        δ * D.coins * D.reads := by
    obtain ⟨y,hy,le⟩ := h j (mem_range.mp hj)
    refine le_trans (sum_le_sum fun v hv => ?_) le
    conv_rhs =>
      enter [3]
      rw [← show (∑ _s ∈ range D.reads, (0:ℝ)) = 0 by simp]
    rw [← sum_ite_irrel]
    refine sum_le_sum fun s _ => ?_
    unfold project
    by_cases good : D.answer (i,j) v s (x v j) = q (D.query (i,j) v s)
    · rw [ite_eq_left good,hy v (mem_range.mp hv)]
      unfold miss
      split
      · split_ifs <;> norm_num
      next bad =>
        cases hu : y v with
        | none => exact False.elim (bad (Or.inl (by simp [hu])))
        | some u =>
          have hm : LineTest.Misses (outputBits (NandCode.request w R j)) B (some u) := by
            refine ⟨u,rfl,fun σ hσ same => bad (Or.inr ⟨view σ,mem_image_of_mem view hσ,?_⟩)⟩
            rw [hu,Option.map_some,same,eq σ j (mem_range.mp hj)]
          simp [hm]
    · simp [good,miss]
  refine (sum_le_sum bound).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_mul]
  ring

end General.Compressed.Decoder
