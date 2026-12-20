import DecoderCharge
import DecoderRoute
import RowSound
import DecoderYes

/-! Composition soundness with additive decoder error and a factor L
on the outer soundness. No independence of proposed views is required. -/
namespace General.Compressed.Decoder

open Finset
variable {m n L : ℕ} (D : Decoder m n) (T : ViewTest m)

theorem composed_no_rows {ok : ℕ → Point → Bool} {Δ δ : ℝ} (h : D.Regular T)
    (outer : T.SoundOnViews ok Δ) (inner : D.RowSound T ok L δ) :
    D.composed.SoundOnViews D.accept (δ + L * Δ) := by
  classical
  intro p v hv
  obtain ⟨V,valid,bad⟩ := D.rows_global T inner p (D.piece T v)
  have onCoins := sum_le_sum (s := range D.coins) (fun r hr =>
    D.one_coin T h outer p v hv V valid (mem_range.mp hr))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at onCoins
  have count : D.composed.tapes * D.composed.slots =
      D.coins * (T.tapes*T.slots) * D.reads := by
    rw [← D.regular_count T h]
    simp only [composed]
    ring
  change D.composed.score p v ≤ (δ + L * Δ) * (D.composed.tapes * D.composed.slots : ℕ)
  rw [D.composed_score T h,count]
  refine onCoins.trans ((add_le_add_left bad _).trans ?_)
  push_cast
  exact le_of_eq (by ring)

theorem composed_no {ok : ℕ → Point → Bool} {Δ δ : ℝ} (h : D.Regular T)
    (outer : T.SoundOnViews ok Δ) (inner : D.TapeSound T ok L δ) :
    D.composed.SoundOnViews D.accept (δ + L * Δ) :=
  D.composed_no_rows T h outer (D.rows_of_tape T inner)

end General.Compressed.Decoder
