import Wire

/-! Soundness of the rotation-regularized test: the occurrence graph at each
location mixes, so the additive loss is the spectral expansion. -/
namespace General.Compressed.ViewTest

open Finset Cslib

variable {m k : ℕ} (T : ViewTest m) {turn : Turn} {ε : ℝ}

theorem realizes_turns (h : T.Realizes k turn ε) : T.Turns k turn := by
  have key : ∀ z ∈ T.positions, ∀ d (hd : d < k),
      ∃ G : RotationMap ↥(T.fiber (T.atPos z)) (Fin k), ∃ hz : z ∈ T.fiber (T.atPos z),
      turn z d = ((G.rot (⟨z,hz⟩,⟨d,hd⟩)).1.val,(G.rot (⟨z,hz⟩,⟨d,hd⟩)).2.val) ∧
      ∀ (u : ↥(T.fiber (T.atPos z))) (e : Fin k),
        turn u.val e.val = ((G.rot (u,e)).1.val,(G.rot (u,e)).2.val) := by
    intro z hz d hd
    obtain ⟨G,_,spec⟩ := h (T.atPos z)
    have hz' : z ∈ T.fiber (T.atPos z) := mem_filter.mpr ⟨hz,rfl⟩
    exact ⟨G,hz',spec ⟨z,hz'⟩ ⟨d,hd⟩,spec⟩
  refine ⟨?_,?_,?_⟩
  · intro z hz d hd
    obtain ⟨G,hz',e,_⟩ := key z hz d hd
    rw [e]
    exact ⟨(mem_filter.mp (G.rot (⟨z,hz'⟩,⟨d,hd⟩)).1.2).1,(G.rot (⟨z,hz'⟩,⟨d,hd⟩)).2.2⟩
  · intro z hz d hd
    obtain ⟨G,hz',e,spec⟩ := key z hz d hd
    rw [e]
    have := spec (G.rot (⟨z,hz'⟩,⟨d,hd⟩)).1 (G.rot (⟨z,hz'⟩,⟨d,hd⟩)).2
    rw [this]
    simp only [Prod.mk.eta,G.rot_rot]
  · intro z hz d hd
    obtain ⟨G,hz',e,_⟩ := key z hz d hd
    rw [e]
    exact (mem_filter.mp (G.rot (⟨z,hz'⟩,⟨d,hd⟩)).1.2).2

private theorem card_sub {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    ((univ : Finset ↥s).filter fun i => P i.val).card = (s.filter P).card := by
  rw [card_filter,card_filter,univ_eq_attach]
  exact sum_attach s (fun x => if P x then 1 else 0)

private theorem fiber_mix (h : T.Realizes k turn ε) (a : Pos → Cube m) (c : ℕ → Cube m)
    (y : ℕ) (b : Cube m)
    (best : ∀ t, ((T.fiber y).filter fun i => a i = t).card ≤
      ((T.fiber y).filter fun i => a i = b).card) :
    ∑ z ∈ T.fiber y, ∑ d ∈ range k, (if a z = c (T.rank (turn z d).1) then (1:ℝ) else 0) ≤
      k * ((((T.fiber y).filter fun i => a i = b).card : ℝ) + ε * (T.fiber y).card) := by
  rcases (T.fiber y).eq_empty_or_nonempty with he | ⟨x,hx⟩
  · rw [he]
    simp
  · obtain ⟨G,hG,spec⟩ := h y
    have : Nonempty ↥(T.fiber y) := ⟨⟨x,hx⟩⟩
    have mix := mixing_labels G (fun i => a i.val) (fun i => c (T.rank i.val)) b
      (fun t => by rw [card_sub (T.fiber y) (fun i => a i = t),
        card_sub (T.fiber y) (fun i => a i = b)]; exact best t)
    rw [card_sub (T.fiber y) (fun i => a i = b),Fintype.card_fin,Fintype.card_coe] at mix
    have lhs : ∑ z ∈ T.fiber y, ∑ d ∈ range k,
        (if a z = c (T.rank (turn z d).1) then (1:ℝ) else 0) =
        ∑ z : ↥(T.fiber y) × Fin k,
          if a z.1.val = c (T.rank (G.neighbor z.1 z.2).val) then (1:ℝ) else 0 := by
      rw [Fintype.sum_prod_type,← sum_attach (T.fiber y),← univ_eq_attach]
      refine sum_congr rfl fun z _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun d _ => ?_
      simp only [RotationMap.neighbor,spec z d]
      exact if_congr Iff.rfl rfl rfl
    rw [lhs]
    refine mix.trans ?_
    gcongr

private theorem spread_score (p v : ℕ → Cube m) :
    (T.spread k turn).score p v = ∑ z ∈ T.positions, ∑ d ∈ range k,
      if T.proposed v z = p (T.rank (turn z d).1) then (1:ℝ) else 0 := by
  rw [score_eq]
  change ∑ z ∈ range T.tapes ×ˢ range (T.slots * k),
      (if T.answer z.1 (z.2 / k) (v z.1) = p (T.rank (turn (z.1,z.2 / k) (z.2 % k)).1)
        then (1:ℝ) else 0) =
    ∑ z ∈ range T.tapes ×ˢ range T.slots, ∑ d ∈ range k,
      if T.answer z.1 z.2 (v z.1) = p (T.rank (turn z d).1) then (1:ℝ) else 0
  rw [sum_product,sum_product]
  refine sum_congr rfl fun i _ => ?_
  rw [Decoder.sum_range_mul_split]
  refine sum_congr rfl fun j _ => sum_congr rfl fun d hd => ?_
  obtain ⟨e1,e2⟩ := Decoder.div_mod_split (j := j) (mem_range.mp hd)
  rw [e1,e2]

theorem spread_no (hk : 0 < k) (h : T.Realizes k turn ε)
    {ok : ℕ → Point → Bool} {δ : ℝ} (no : T.SoundOnViews ok δ) :
    (T.spread k turn).SoundOnViews ok (δ + ε) := by
  intro p v hv
  let w := fun z : Pos => ∑ d ∈ range k,
    if T.proposed v z = p (T.rank (turn z d).1) then (1:ℝ) else 0
  obtain ⟨q,hq⟩ := aggregate_fibers T.positions T.atPos (T.proposed v) w k ε (by
    intro y f b best
    exact fiber_mix T h (T.proposed v) p y b best)
  change (T.spread k turn).score p v ≤ (δ + ε) * (T.tapes * (T.slots * k) : ℕ)
  rw [spread_score T p v]
  rw [← T.score_eq q v,show T.positions.card = T.tapes*T.slots by simp [positions]] at hq
  apply hq.trans
  have old : T.score q v ≤ δ * (T.tapes * T.slots : ℕ) := no q v hv
  have hk' : (0:ℝ) ≤ k := Nat.cast_nonneg k
  calc (k:ℝ) * (T.score q v + ε * ((T.tapes * T.slots : ℕ) : ℝ))
      ≤ k * (δ * (T.tapes * T.slots : ℕ) + ε * ((T.tapes * T.slots : ℕ) : ℝ)) := by gcongr
    _ = (δ + ε) * (T.tapes * (T.slots * k) : ℕ) := by push_cast; ring

end General.Compressed.ViewTest

