import Decoder

namespace General.Compressed.Decoder
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

/-- One inner proof per outer tape, chosen uniformly in the tape index. -/
theorem inner_proofs (ok : ℕ → Point → Bool) (inner : D.Encodes T ok)
    (view : ℕ → Cube m) (hacc : T.Accepting ok view) :
    ∃ p : ℕ → ℕ → Cube n, ∀ t < T.tapes, ∀ j < T.slots, ∀ r < D.coins, ∃ x : Cube n,
      D.decode (t,j) r x = some (T.answer t j (view t)) ∧
      ∀ s < D.reads, D.answer (t,j) r s x = p t (D.query (t,j) r s) := by
  have key : ∀ t, ∃ q : ℕ → Cube n, t < T.tapes → ∀ j < T.slots, ∀ r < D.coins,
      ∃ x : Cube n, D.decode (t,j) r x = some (T.answer t j (view t)) ∧
        ∀ s < D.reads, D.answer (t,j) r s x = q (D.query (t,j) r s) := by
    intro t
    by_cases ht : t < T.tapes
    · obtain ⟨q,hq⟩ := inner t ht (view t) (hacc t ht)
      exact ⟨q,fun _ => hq⟩
    · exact ⟨fun _ _ => false,fun h => absurd h ht⟩
  choose p hp using key
  exact ⟨p,fun t ht => hp t ht⟩

/-- Local inner blocks, chosen uniformly in (tape, slot, coin). -/
theorem inner_blocks (view : ℕ → Cube m) (p : ℕ → ℕ → Cube n)
    (hp : ∀ t < T.tapes, ∀ j < T.slots, ∀ r < D.coins, ∃ x : Cube n,
      D.decode (t,j) r x = some (T.answer t j (view t)) ∧
      ∀ s < D.reads, D.answer (t,j) r s x = p t (D.query (t,j) r s)) :
    ∃ X : ℕ → ℕ → ℕ → Cube n, ∀ t < T.tapes, ∀ j < T.slots, ∀ r < D.coins,
      D.decode (t,j) r (X t j r) = some (T.answer t j (view t)) ∧
      ∀ s < D.reads, D.answer (t,j) r s (X t j r) = p t (D.query (t,j) r s) := by
  have key : ∀ t j r, ∃ x : Cube n, t < T.tapes → j < T.slots → r < D.coins →
      D.decode (t,j) r x = some (T.answer t j (view t)) ∧
      ∀ s < D.reads, D.answer (t,j) r s x = p t (D.query (t,j) r s) := by
    intro t j r
    by_cases h : t < T.tapes ∧ j < T.slots ∧ r < D.coins
    · obtain ⟨x,hx⟩ := hp t h.1 j h.2.1 r h.2.2
      exact ⟨x,fun _ _ _ => hx⟩
    · exact ⟨fun _ => false,fun h1 h2 h3 => absurd ⟨h1,h2,h3⟩ h⟩
  choose X hX using key
  exact ⟨X,fun t ht j hj r hr => hX t j r ht hj hr⟩

/-- Packed composed views, chosen uniformly in the composed tape. -/
theorem packed_views (h : D.Regular T) (pack : D.Packs) (proof : ℕ → Cube m)
    (view : ℕ → Cube m) (X : ℕ → ℕ → ℕ → Cube n)
    (hview : ∀ i < T.tapes, ∀ j < T.slots, T.answer i j (view i) = proof (T.query i j))
    (hX : ∀ t < T.tapes, ∀ j < T.slots, ∀ r < D.coins,
      D.decode (t,j) r (X t j r) = some (T.answer t j (view t))) :
    ∃ V : ℕ → Cube n, ∀ a < D.coins * D.locs,
      D.guess (List.ofFn (V a)) = proof (a % D.locs) ∧
      ∀ d < D.degree, D.block (List.ofFn (V a)) d =
        X (D.route (a % D.locs) d).1 (D.route (a % D.locs) d).2 (a / D.locs) := by
  have key : ∀ a, ∃ x : Cube n, a < D.coins * D.locs →
      D.guess (List.ofFn x) = proof (a % D.locs) ∧
      ∀ d < D.degree, D.block (List.ofFn x) d =
        X (D.route (a % D.locs) d).1 (D.route (a % D.locs) d).2 (a / D.locs) := by
    intro a
    by_cases ha : a < D.coins * D.locs
    · have hi : a % D.locs < D.locs := Nat.mod_lt _ h.locs
      have hr : a / D.locs < D.coins := (Nat.div_lt_iff_lt_mul h.locs).mpr ha
      obtain ⟨x,hx1,hx2⟩ := pack (a % D.locs) hi (a / D.locs) hr (proof (a % D.locs))
        (fun d => X (D.route (a % D.locs) d).1 (D.route (a % D.locs) d).2 (a / D.locs))
        (by
          intro d hd
          have hz := h.route _ hi d hd
          have hloc := h.loc _ hi d hd
          simp only [ViewTest.positions, Finset.mem_product, Finset.mem_range] at hz
          have e := hX _ hz.1 _ hz.2 _ hr
          rw [hview _ hz.1 _ hz.2] at e
          simp only [ViewTest.atPos] at hloc
          rw [hloc] at e
          exact e)
      exact ⟨x,fun _ => ⟨hx1,hx2⟩⟩
    · exact ⟨fun _ => false,fun h' => absurd h' ha⟩
  choose V hV using key
  exact ⟨V,hV⟩

theorem composed_yes (h : D.Regular T) (ok : ℕ → Point → Bool) (inner : D.Encodes T ok) (pack : D.Packs)
    (outer : T.HasProof ok) : D.composed.HasProof D.accept := by
  obtain ⟨proof,view,hacc,hview⟩ := outer
  obtain ⟨p,hp⟩ := inner_proofs D T ok inner view hacc
  obtain ⟨X,hX⟩ := inner_blocks D T view p hp
  obtain ⟨V,hV⟩ := packed_views D T h pack proof view X hview
    (fun t ht j hj r hr => (hX t ht j hj r hr).1)
  refine ⟨fun k => p k.unpair.1 k.unpair.2, V, ?_, ?_⟩
  · intro a ha
    have ha' : a < D.coins * D.locs := ha
    have hi : a % D.locs < D.locs := Nat.mod_lt _ h.locs
    have hr : a / D.locs < D.coins := (Nat.div_lt_iff_lt_mul h.locs).mpr ha'
    obtain ⟨hg,hb⟩ := hV a ha'
    simp only [accept, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    intro d hd
    rw [hb d hd, hg]
    have hz := h.route _ hi d hd
    have hloc := h.loc _ hi d hd
    simp only [ViewTest.positions, Finset.mem_product, Finset.mem_range] at hz
    have e := (hX _ hz.1 _ hz.2 _ hr).1
    rw [hview _ hz.1 _ hz.2] at e
    simp only [ViewTest.atPos] at hloc
    rw [hloc] at e
    exact e
  · intro a ha b hb
    have ha' : a < D.coins * D.locs := ha
    have hb' : b < D.degree * D.reads := hb
    have hi : a % D.locs < D.locs := Nat.mod_lt _ h.locs
    have hr : a / D.locs < D.coins := (Nat.div_lt_iff_lt_mul h.locs).mpr ha'
    have hd : b / D.reads < D.degree := (Nat.div_lt_iff_lt_mul h.reads).mpr hb'
    have hs : b % D.reads < D.reads := Nat.mod_lt _ h.reads
    obtain ⟨_,hblk⟩ := hV a ha'
    have hz := h.route _ hi _ hd
    simp only [ViewTest.positions, Finset.mem_product, Finset.mem_range] at hz
    have e := (hX _ hz.1 _ hz.2 _ hr).2 _ hs
    simp only [composed]
    rw [hblk _ hd, e, Nat.unpair_pair]

end General.Compressed.Decoder

