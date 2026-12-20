import Decoder

/-! Reindexing the composed test along the routing bijection. -/
namespace General.Compressed.Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

/-- Split a range of length `n * k` into `n` consecutive blocks of length `k`. -/
theorem sum_range_mul_split {β : Type*} [AddCommMonoid β] (n k : ℕ) (f : ℕ → β) :
    ∑ u ∈ range (n * k), f u = ∑ j ∈ range n, ∑ t ∈ range k, f (j * k + t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem div_mod_split {k j t : ℕ} (ht : t < k) : (j * k + t) / k = j ∧ (j * k + t) % k = t := by
  have hk : 0 < k := by omega
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ht, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

/-- The routing map is a bijection from ports onto the positions of the outer test. -/
theorem route_sum {β : Type*} [AddCommMonoid β] {D : Decoder m n} {T : ViewTest m}
    (h : D.Regular T) (g : ℕ × ℕ → β) :
    ∑ q ∈ D.ports, g (D.route q.1 q.2) = ∑ z ∈ T.positions, g z := by
  refine Finset.sum_nbij' (fun q => D.route q.1 q.2) (fun z => (T.atPos z, D.back z))
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    simp only [ports, Finset.mem_product, Finset.mem_range] at hq
    exact h.route q.1 hq.1 q.2 hq.2
  · intro z hz
    obtain ⟨h1, h2, -⟩ := h.onto z hz
    simp only [ports, Finset.mem_product, Finset.mem_range]
    exact ⟨h1, h2⟩
  · intro q hq
    simp only [ports, Finset.mem_product, Finset.mem_range] at hq
    exact Prod.ext (h.loc q.1 hq.1 q.2 hq.2) (h.back q.1 hq.1 q.2 hq.2)
  · intro z hz
    exact (h.onto z hz).2.2
  · intro q _
    rfl

theorem regular_count (h : D.Regular T) : D.locs * D.degree = T.tapes * T.slots := by
  have hp : D.ports.card = D.locs * D.degree := by
    simp [ports]
  have ht : T.positions.card = T.tapes * T.slots := by
    simp [ViewTest.positions]
  rw [← hp, ← ht, Finset.card_eq_sum_ones, Finset.card_eq_sum_ones]
  exact route_sum h (fun _ => 1)

theorem composed_score (h : D.Regular T) (p v : ℕ → Cube n) :
  D.composed.score p v = ∑ r ∈ range D.coins, ∑ z ∈ T.positions, D.hits p z r (D.piece T v r z) := by
  rw [ViewTest.score_eq,
    show D.composed.positions = range (D.coins * D.locs) ×ˢ range (D.degree * D.reads) from rfl,
    Finset.sum_product, sum_range_mul_split]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← route_sum h, show D.ports = range D.locs ×ˢ range D.degree from rfl, Finset.sum_product]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [sum_range_mul_split]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Finset.mem_range.mp hd
  simp only [hits, piece, h.loc i hi' d hd', h.back i hi' d hd']
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs' := Finset.mem_range.mp hs
  obtain ⟨a1, a2⟩ := div_mod_split (j := r) hi'
  obtain ⟨b1, b2⟩ := div_mod_split (j := d) hs'
  simp only [ViewTest.proposed, ViewTest.atPos, composed, a1, a2, b1, b2]

end General.Compressed.Decoder

