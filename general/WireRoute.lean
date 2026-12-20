import Wire

/-! Regularity and completeness of the spread test. -/
namespace General.Compressed.ViewTest
open General.Compressed.Decoder

variable {m n k : ℕ} (T : ViewTest m) {turn : Turn}

theorem wr_mem {S : ViewTest m} {z : Pos} :
    z ∈ S.positions ↔ z.1 < S.tapes ∧ z.2 < S.slots := by
  simp [positions, Finset.mem_product]

theorem wr_unrank_rank {z : Pos} (hz : z.2 < T.slots) : T.unrank (T.rank z) = z := by
  obtain ⟨a, b⟩ := z
  obtain ⟨h1, h2⟩ := div_mod_split (j := a) hz
  simp only [unrank, rank, h1, h2]

theorem wr_rank_unrank (u : ℕ) : T.rank (T.unrank u) = u := by
  simp only [rank, unrank]
  exact Nat.div_add_mod' u T.slots

theorem wr_lt {a b s k : ℕ} (ha : a < s) (hb : b < k) : a * k + b < s * k := by
  calc a * k + b < (a + 1) * k := by rw [Nat.succ_mul]; omega
    _ ≤ s * k := Nat.mul_le_mul_right _ ha

theorem wr_rank_lt {z : Pos} (hz : z ∈ T.positions) : T.rank z < T.tapes * T.slots := by
  obtain ⟨h1, h2⟩ := wr_mem.1 hz
  exact wr_lt h1 h2

theorem wr_unrank_mem (hs : 0 < T.slots) {u : ℕ} (hu : u < T.tapes * T.slots) :
    T.unrank u ∈ T.positions :=
  wr_mem.2 ⟨(Nat.div_lt_iff_lt_mul hs).2 hu, Nat.mod_lt u hs⟩

theorem spread_yes (hk : 0 < k) (h : T.Turns k turn) {ok : ℕ → Point → Bool}
    (yes : T.HasProof ok) : (T.spread k turn).HasProof ok := by
  obtain ⟨proof, view, hacc, hans⟩ := yes
  refine ⟨fun u => proof (T.atPos (T.unrank u)), view, hacc, ?_⟩
  intro i hi u hu
  have hu' : u / k < T.slots := (Nat.div_lt_iff_lt_mul hk).2 hu
  have hz : ((i, u / k) : Pos) ∈ T.positions := wr_mem.2 ⟨hi, hu'⟩
  have hd : u % k < k := Nat.mod_lt u hk
  obtain ⟨hw, -⟩ := h.valid _ hz _ hd
  have hs := h.same _ hz _ hd
  show T.answer i (u / k) (view i) =
    proof (T.atPos (T.unrank (T.rank (turn (i, u / k) (u % k)).1)))
  rw [wr_unrank_rank T (wr_mem.1 hw).2, hs]
  exact hans i hi (u / k) hu'

theorem spread_regular (hk : 0 < k) (h : T.Turns k turn) (ht : 0 < T.tapes) (hs : 0 < T.slots)
    (D : Decoder m n) (hl : D.locs = T.tapes*T.slots) (hd : D.degree = k)
    (hr : D.route = T.incoming k turn) (hb : D.back = reversePort k turn)
    (hc : 0 < D.coins) (hq : 0 < D.reads) : D.Regular (T.spread k turn) := by
  have key : ∀ i < T.tapes * T.slots, ∀ d < k,
      turn ((T.incoming k turn i d).1, (T.incoming k turn i d).2 / k)
        ((T.incoming k turn i d).2 % k) = (T.unrank i, d) := by
    intro i hi d hd'
    obtain ⟨-, hv2⟩ := h.valid _ (T.wr_unrank_mem hs hi) d hd'
    simp only [incoming]
    rw [(div_mod_split hv2).1, (div_mod_split hv2).2]
    exact h.inv _ (T.wr_unrank_mem hs hi) d hd'
  refine
    { locs := by rw [hl]; exact Nat.mul_pos ht hs
      reads := hq
      coins := hc
      degree := by rw [hd]; exact hk
      route := ?_
      loc := ?_
      back := ?_
      onto := ?_ }
  · intro i hi d hd'
    rw [hl] at hi
    rw [hd] at hd'
    rw [hr]
    obtain ⟨hv, hv2⟩ := h.valid _ (T.wr_unrank_mem hs hi) d hd'
    obtain ⟨hv1, hv1'⟩ := wr_mem.1 hv
    refine wr_mem.2 ⟨?_, ?_⟩
    · exact hv1
    · exact wr_lt hv1' hv2
  · intro i hi d hd'
    rw [hl] at hi
    rw [hd] at hd'
    rw [hr]
    show T.rank (turn ((T.incoming k turn i d).1, (T.incoming k turn i d).2 / k)
        ((T.incoming k turn i d).2 % k)).1 = i
    rw [key i hi d hd']
    exact T.wr_rank_unrank i
  · intro i hi d hd'
    rw [hl] at hi
    rw [hd] at hd'
    rw [hb, hr]
    show (turn ((T.incoming k turn i d).1, (T.incoming k turn i d).2 / k)
        ((T.incoming k turn i d).2 % k)).2 = d
    rw [key i hi d hd']
  · rintro ⟨a, b⟩ hz
    obtain ⟨ha, hb'⟩ := wr_mem.1 hz
    change a < T.tapes at ha
    change b < T.slots * k at hb'
    have hw : ((a, b / k) : Pos) ∈ T.positions :=
      wr_mem.2 ⟨ha, (Nat.div_lt_iff_lt_mul hk).2 hb'⟩
    have he : b % k < k := Nat.mod_lt b hk
    obtain ⟨ht1, ht2⟩ := h.valid _ hw _ he
    rw [hl, hd, hb, hr]
    show T.rank (turn (a, b / k) (b % k)).1 < T.tapes * T.slots ∧
      (turn (a, b / k) (b % k)).2 < k ∧
      T.incoming k turn (T.rank (turn (a, b / k) (b % k)).1) (turn (a, b / k) (b % k)).2 = (a, b)
    refine ⟨T.wr_rank_lt ht1, ht2, ?_⟩
    simp only [incoming]
    rw [wr_unrank_rank T (wr_mem.1 ht1).2, h.inv _ hw _ he]
    exact Prod.ext rfl (Nat.div_add_mod' b k)

end General.Compressed.ViewTest

