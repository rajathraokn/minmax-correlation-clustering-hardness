import Visible

namespace General.Compressed.StarGame
open Finset

/-- Coordinate mapping: `(j, q)` with `j < n`, `q < r` lands in `range (n*r)`. -/
theorem coord_lt (n r j q : ℕ) (hj : j < n) (hq : q < r) : j * r + q < n * r := by
  calc j * r + q < j * r + r := Nat.add_lt_add_left hq _
    _ = (j + 1) * r := by ring
    _ ≤ n * r := Nat.mul_le_mul (Nat.succ_le_of_lt hj) le_rfl

/-- Weighted list-decoding bound. -/
theorem prefix_bound (n r k d : ℕ)
    (hk : k ≤ n * r) (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (δ : ℝ) (hδ : 0 ≤ δ)
    (h : ∑ i ∈ Finset.range (n * r + k), f i ≤ δ * ((d * (n * r + k) : ℕ) : ℝ)) :
    ∑ i ∈ Finset.range (n * r), f i ≤ (2 * δ) * ((r * d * n : ℕ) : ℝ) := by
  have h1 : ∑ i ∈ Finset.range (n * r), f i ≤ ∑ i ∈ Finset.range (n * r + k), f i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right _ _))
      (fun i _ _ => hf i)
  have hnat : d * (n * r + k) ≤ 2 * (r * d * n) := by
    calc d * (n * r + k) ≤ d * (n * r + n * r) :=
          Nat.mul_le_mul le_rfl (Nat.add_le_add_left hk _)
      _ = 2 * (r * d * n) := by ring
  have h2 : ((d * (n * r + k) : ℕ) : ℝ) ≤ 2 * ((r * d * n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  calc ∑ i ∈ Finset.range (n * r), f i
      ≤ δ * ((d * (n * r + k) : ℕ) : ℝ) := le_trans h1 h
    _ ≤ δ * (2 * ((r * d * n : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left h2 hδ
    _ = (2 * δ) * ((r * d * n : ℕ) : ℝ) := by ring


variable {m : ℕ} (G : StarGame m) (T : ViewTest m) {ok : ℕ → Point → Bool}
    {c : ℕ → NandCode} {w R k : ℕ}

theorem visible_yes (coins : 0 < G.coins)
    (spec : ∀ i < T.tapes, NandCode.Witness (c i) w R k T ok i)
    (yes : ∀ i < T.tapes, ∀ y : NandCode.Solution (c i),
      ∃ (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height),
      ∀ j < T.slots * R + k, ∀ r < G.coins, ∀ s < G.reads,
        let a := l (G.query (i,j) r s)
        G.projection (i,j) r s a = some (f (G.center (i,j) r)) ∧
          G.value (i,j) r s a = some (NandCode.symbol (m := m) w y j)) :
    (G.visible R).Complete T ok := by
  intro i hi y
  obtain ⟨x,hx⟩ := (spec i hi).forward y
  obtain ⟨l,f,hf⟩ := yes i hi x
  refine ⟨l,f,fun j hj u hu s hs => ?_⟩
  have hq : u / G.coins < R := (Nat.div_lt_iff_lt_mul coins).mpr hu
  have idx := coord_lt _ _ _ _ hj hq
  have h := hf _ (idx.trans_le (Nat.le_add_right _ k)) _ (Nat.mod_lt u coins) s hs
  rw [hx j hj _ hq] at h
  exact h

open scoped Classical in
noncomputable def circuitCost {i : ℕ} (w : ℕ) (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height)
    (S : Finset (NandCode.Solution (c i))) (j r s : ℕ) : ℝ :=
  let a := l (G.query (i,j) r s)
  let out := G.value (i,j) r s a
  if G.projection (i,j) r s a = some (f (G.center (i,j) r)) then
    if out = none ∨ ∃ x ∈ S, out = some (NandCode.symbol w x j) then 0 else 1
  else 0

private theorem miss_le {P Q : Prop} [Decidable P] [Decidable Q] (h : Q → P) :
    (if P then (0 : ℝ) else 1) ≤ (if Q then 0 else 1) := by
  split_ifs with hp hq hq
  · exact le_rfl
  · exact zero_le_one
  · exact absurd (h hq) hp
  · exact le_rfl

theorem visible_no {L : ℕ} {δ : ℝ} (nn : 0 ≤ δ) (aux : k ≤ T.slots*R)
    (spec : ∀ i < T.tapes, NandCode.Witness (c i) w R k T ok i)
    (sound : ∀ i < T.tapes, ∀ (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height),
      ∃ S : Finset (NandCode.Solution (c i)), S.card ≤ L ∧
        (∑ j ∈ range (T.slots*R + k), ∑ r ∈ range G.coins, ∑ s ∈ range G.reads,
          G.circuitCost (i := i) (c := c) w l f S j r s) ≤
          δ * ((G.coins*G.reads*(T.slots*R+k) : ℕ) : ℝ)) :
    (G.visible R).Sound T ok L (2*δ) := by
  classical
  intro i hi l f
  obtain ⟨S,hs,hb⟩ := sound i hi l f
  choose v hv using (spec i hi).backward
  refine ⟨S.image v, card_image_le.trans hs, ?_⟩
  have hb' := prefix_bound T.slots R k (G.coins*G.reads) aux
    (fun j => ∑ r ∈ range G.coins, ∑ s ∈ range G.reads,
      G.circuitCost (i := i) (c := c) w l f S j r s)
    (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by
      simp only [circuitCost]; split_ifs <;> norm_num) δ nn hb
  rw [Decoder.sum_range_mul_split] at hb'
  change (∑ j : Fin T.slots, ∑ u : Fin (R * G.coins), ∑ s : Fin G.reads,
    (G.visible R).cost T ok l f (S.image v) j.val u.val s.val) ≤
    2*δ * ((R*G.coins*T.slots*G.reads : ℕ) : ℝ)
  let g := (G.visible R).cost T ok l f (S.image v)
  have changeSum : (∑ j : Fin T.slots, ∑ u : Fin (R * G.coins), ∑ s : Fin G.reads,
      g j.val u.val s.val) =
      ∑ j ∈ range T.slots, ∑ u ∈ range (R * G.coins), ∑ s ∈ range G.reads, g j u s := by
    simp_rw [sum_range]
  rw [changeSum]
  refine le_trans ?_ (hb'.trans (le_of_eq ?_))
  · refine sum_le_sum fun j hj => ?_
    rw [Decoder.sum_range_mul_split]
    refine sum_le_sum fun q hq => sum_le_sum fun r hr => sum_le_sum fun s _ => ?_
    obtain ⟨hd,hm⟩ := Decoder.div_mod_split (j := q) (mem_range.mp hr)
    simp only [g,cost,visible,visiblePos,query,projection,hd,hm,circuitCost]
    split
    next hp =>
      simp only [hp, ↓reduceIte]
      unfold Decoder.miss
      apply miss_le
      rintro (h0 | ⟨x,hx,hx'⟩)
      · exact Or.inl h0
      · exact Or.inr ⟨v x, mem_image_of_mem v hx, hx'.trans
          (congrArg some (hv x j (mem_range.mp hj) q (mem_range.mp hq)))⟩
    next hp => simp [hp]
  · push_cast
    ring

end General.Compressed.StarGame
