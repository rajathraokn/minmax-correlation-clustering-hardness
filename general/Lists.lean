import Tree
import Packing
import Decode

/-! Recovering bounded lists from active queries and decoding Label Cover. -/
namespace General.Compressed

open Cslib.Complexity Cslib.PCP.Encoded

variable {α : Type}

/-- Merge the deletion tests for the requested family, then take a
transversal of all small active sets. It meets every active query. -/
theorem table_list [Fintype α] [DecidableEq α] {b m : ℕ} (hb : 1 ≤ b) (hm : Fintype.card α ≤ 2^m)
    (Q : Finset (Finset α)) :
    ∃ T : Finset (Probe α b), T.card ≤ Q.card * (b+1)^(2*(b+1)*m) ∧
      (∀ t ∈ T, Legal t) ∧ ∀ A : Finset α → Prop, ¬ A ∅ → NoPack b A →
      (∀ t ∈ T, Pass A t) → ∃ L : Finset α, L.card ≤ b*b ∧
        ∀ X ∈ Q, A X → ¬ Disjoint X L := by
  classical
  choose T size legal prop using fun X : Finset α =>
    deletion_tree hb X ((Finset.card_le_univ X).trans hm)
  refine ⟨Q.biUnion T, Finset.card_biUnion_le_card_mul _ _ _
    (fun X _ => (Nat.le_succ _).trans (size X)), ?_, ?_⟩
  · intro t ht
    obtain ⟨X,_,h⟩ := Finset.mem_biUnion.mp ht
    exact legal X t h
  intro A hA pack pass
  let I := Finset.univ.filter fun Y : Finset α => Y.card ≤ b ∧ A Y
  have mem (Y : Finset α) : Y ∈ I ↔ Y.card ≤ b ∧ A Y := by simp [I]
  have ne (Y) (h : Y ∈ I) : Y.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    rintro rfl
    exact hA ((mem _).mp h).2
  obtain ⟨L, hl, meets⟩ := hit (b := b) I id (fun Y h => ((mem Y).mp h).1) ne
    (fun s hs => pack s (fun j => ((mem _).mp (hs j)).1) (fun j => ((mem _).mp (hs j)).2))
  refine ⟨L, hl, ?_⟩
  intro X hx active dis
  have step (t) (ht : t ∈ T X) (ha : A t.1) : ∃ i, A (t.2 i) := by
    obtain ⟨i, hi⟩ := pass t (Finset.mem_biUnion.mpr ⟨X, hx, ht⟩)
    exact ⟨i, hi.mpr ha⟩
  obtain ⟨Y, sub, small, act⟩ := prop X A step active
  exact meets Y ((mem Y).mpr ⟨small,act⟩) (dis.mono_left sub)

private theorem enumerate [Nonempty α] {n : ℕ} {S : Finset α} (small : S.card ≤ n) :
    ∃ p : Fin n → α, ∀ a ∈ S, ∃ i, p i = a := by
  classical
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using small)
  let d : Fin n → α := fun _ => Classical.arbitrary α
  exact ⟨Function.extend e Subtype.val d, fun a ha =>
    ⟨e ⟨a,ha⟩, e.injective.extend_apply Subtype.val d ⟨a,ha⟩⟩⟩

/-- Try one global pair of list positions. Every edge is satisfied by
some pair, so the sum of their satisfied-edge counts covers all edges. -/
theorem list_decode [Fintype α] [DecidableEq α] [Nonempty α] {b : ℕ} (hb : 1 ≤ b) (G : Graph (α → α))
    (l r : ℕ → Finset α) (hl : ∀ u, (l u).card ≤ b*b) (hr : ∀ v, (r v).card ≤ b*b)
    (he : ∀ e ∈ G.edges, ¬ Disjoint ((l e.src).image e.constraint) (r e.dst)) :
    1 / ((b : ℝ) * b * (b * b)) ≤ 1 - (G.toGraph projectionEval).unsatVal := by
  classical
  have hb' : 1 ≤ (b : ℝ) := Nat.one_le_cast.mpr hb
  have h2 := one_le_mul_of_one_le_of_one_le hb' hb'
  have h4 := one_le_mul_of_one_le_of_one_le h2 h2
  rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one h4)]
  by_cases hempty : G.edges = []
  · have hs : (G.toGraph projectionEval).Satisfiable := by
      apply (satisfiable_toGraph_projectionEval_iff G).mpr
      exact ⟨fun _ => Classical.arbitrary α, fun _ => Classical.arbitrary α, by simp [hempty]⟩
    rw [((G.toGraph projectionEval).unsatVal_eq_zero_iff).mpr hs, sub_zero, one_mul]
    exact h4
  choose left hleft using fun u => enumerate (hl u)
  choose right hright using fun v => enumerate (hr v)
  let sat (k : Fin (b * b) × Fin (b * b)) := Finset.univ.filter fun i : Fin G.edges.length =>
    (G.edges.get i).constraint (left (G.edges.get i).src k.1) = right (G.edges.get i).dst k.2
  have cover : Finset.univ ⊆ Finset.univ.biUnion sat := by
    intro i _
    let e := G.edges.get i
    obtain ⟨y,hy,hr'⟩ := Finset.not_disjoint_iff.mp (he e (G.edges.get_mem i))
    obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hy
    obtain ⟨a,ha⟩ := hleft e.src x hx
    obtain ⟨c,hc⟩ := hright e.dst y hr'
    refine Finset.mem_biUnion.mpr ⟨(a,c), Finset.mem_univ _, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ?_⟩⟩
    exact (congrArg e.constraint ha).trans (hxy.trans hc.symm)
  have count : G.edges.length ≤ ∑ k, (sat k).card := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_le_card cover).trans Finset.card_biUnion_le
  have pos : 0 < (G.edges.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr hempty)
  apply (mul_le_mul_iff_right₀ pos).mp
  rw [mul_one, ← mul_assoc, mul_comm _ ((b : ℝ) * b * (b * b))]
  calc
    _ ≤ ((∑ k, (sat k).card : ℕ) : ℝ) := Nat.cast_le.mpr count
    _ = ∑ k, ((sat k).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ _k : Fin (b * b) × Fin (b * b),
        G.edges.length * (1 - (G.toGraph projectionEval).unsatVal) :=
      Finset.sum_le_sum fun k _ => card_filter_satisfies_le_mul_one_sub_unsatVal G
        (fun u => left u k.1) (fun v => right v k.2)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
      simp only [Nat.cast_mul]

end General.Compressed
