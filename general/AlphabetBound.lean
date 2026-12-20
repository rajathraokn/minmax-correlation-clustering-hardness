import Aggregate
import CoordinateSum
import FiberBound

/-! Alphabet reduction with additive loss η from pairwise agreement η².
All pairs of edges at a location are counted with multiplicity. -/
namespace General.Compressed.ViewTest

variable {m : ℕ} (T : ViewTest m)

theorem expand_no {k : ℕ} (hk : 0 < k) {code : Cube m → ℕ → Cube m}
    {η δ : ℝ} (hn : 0 ≤ η) (hd : Separated k code η)
    {accept : ℕ → Point → Bool} (h : T.SoundOnViews accept δ) :
    (T.expand k code).SoundOnViews accept (δ + η) := by
  intro p v hv
  let w := fun z => ∑ t ∈ Finset.range k,
    if code (T.proposed v z) t = p (Nat.pair (T.atPos z) t) then (1:ℝ) else 0
  have bound (y : ℕ) := fiber_bound (T.positions.filter fun z => T.atPos z = y)
    (T.proposed v) (fun t => p (Nat.pair y t)) k code hn hd
  obtain ⟨q,hq⟩ := aggregate_fibers T.positions T.atPos (T.proposed v) w k η (by
    intro y f b best
    refine le_trans (le_of_eq ?_) (bound y b best)
    exact Finset.sum_congr rfl fun z hz => by unfold w; rw [(Finset.mem_filter.mp hz).2])
  change (T.expand k code).score p v ≤ (δ + η) * (T.tapes * (T.slots * k) : ℕ)
  rw [expand_score T k hk]
  rw [← T.score_eq q v,show T.positions.card = T.tapes*T.slots by simp [positions]] at hq
  apply hq.trans
  have old : T.score q v ≤ δ * (T.tapes * T.slots : ℕ) := h q v hv
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left old _) (Nat.cast_nonneg k)) ?_
  push_cast
  exact le_of_eq (by ring)

end General.Compressed.ViewTest
