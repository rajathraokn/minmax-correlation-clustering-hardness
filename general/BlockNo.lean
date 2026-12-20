import BlockYes
import BlockTransfer

/-! The list depends on the point strategy alone. The field theorem
handles every requested block without a loss for the slot count. -/
namespace General.Compressed.ClauseField.BlockPlan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option exponentiation.threshold 1700
set_option maxHeartbeats 450000
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m) (ok : ℕ → Point → Bool)
  (N w : ℕ) (c : ℕ → NandCode)

theorem projects_no {δ : ℝ} (large : 4 ≤ N) (hw : w ≤ side N ^ 5)
    (fit : width (scalarPrime 261 N) ≤ n) (err : 1 / (side N : ℝ) ≤ δ)
    (valid : ∀ i < T.tapes, (localInput N w m c i).Valid)
    (spec : ∀ i < T.tapes, NandCode.Witness (c i) w (m+1) m T ok i) :
    (replaceLocal D N w c).ProjectSound T ok (side N ^ 257) δ := by
  classical
  refine Decoder.project_of_blocks _ _ (w := w) (k := m) (R := m+1) (c := c)
    (Nat.succ_pos _) spec ?_
  intro i hi p x
  let U := localInput N w m c i
  let inst : Fact U.q.Prime := primeFact 261 N
  have h : U.Valid := valid i hi
  have field := scalar_decoder (N := N) (a := 128) (w := w)
    h.layout h.baseMap h.tags h.nodes h.rows h.disj large le_rfl hw
    (NandCode.formula_width (c i)) (fun y => BlockInput.unlabel U.q (p (digits _ _ y).val))
  obtain ⟨B,hB,H⟩ := h.sound (K := side N ^ 257)
    (δ := 1 / (side N : ℝ)) fit m p x (by
      obtain ⟨B,hB,H⟩ := field
      exact ⟨B,hB,fun j => H (U.req j)⟩)
  refine ⟨B,hB,fun j _ => ?_⟩
  obtain ⟨y,dec,le⟩ := H j
  exact ⟨y,dec,le.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right err (Nat.cast_nonneg U.tapes))
    (Nat.cast_nonneg U.slots))⟩

end General.Compressed.ClauseField.BlockPlan
