import ViewTest

/-! Completeness and soundness of the view test as a projection game.
Edges are counted with multiplicity: the game's edge list is the full
list of `(tape, slot)` occurrences, with no regularity or distinctness. -/
namespace General.Compressed.ViewTest

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded

variable {m : ℕ} (T : ViewTest m)

@[simp] theorem game_edges : T.game.edges = T.edges := rfl

theorem mem_edges {e : Link m} :
    e ∈ T.edges ↔ ∃ i < T.tapes, ∃ j < T.slots, T.arc i j = e := by
  simp [edges]

/-- Edge count: every `(tape, slot)` pair contributes one edge occurrence. -/
theorem edges_length : T.game.edges.length = T.tapes * T.slots := by
  simp [edges,List.length_flatMap,List.map_const',List.sum_replicate]

/-- Number of edge occurrences satisfying a test, as a sum over tapes. -/
theorem filter_length (p : Link m → Bool) :
    (T.edges.filter p).length =
      ((List.range T.tapes).map fun i =>
        ((List.range T.slots).filter fun j => p (T.arc i j)).length).sum := by
  rw [edges,List.filter_flatMap,List.length_flatMap]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.filter_map,List.length_map]
  rfl

private theorem card_filter_get {α : Type} (l : List α) (p : α → Bool) :
    (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card =
      (l.filter p).length := by
  rw [Finset.card_filter,List.length_filter_eq_sum]
  exact Fin.sum_univ_fun_getElem l fun a => if p a = true then 1 else 0

/-- Edge occurrences satisfied by a labeling `σ`. -/
def satisfied (σ : ℕ → Cube m × Cube m) : ℕ :=
  (T.edges.filter fun e => decide (e.constraint (σ e.src).1 = (σ e.dst).2)).length

/-- The satisfied occurrences are the sum of the hits of the views read off `σ`. -/
theorem satisfied_eq_hits (σ : ℕ → Cube m × Cube m) :
    T.satisfied σ =
      ((List.range T.tapes).map fun i => T.hits (fun y => (σ y).2) i (σ i).1).sum := by
  rw [satisfied,filter_length]
  rfl

/-- Satisfied occurrences number `n * (1 - unsatFrac σ)`, counted with multiplicity. -/
theorem counted (σ : ℕ → Cube m × Cube m) :
    (T.satisfied σ : ℝ) =
      (T.game.edges.length : ℝ) * (1 - (T.game.toGraph projectionEval).unsatFrac σ) := by
  let H := T.game.toGraph projectionEval
  let e := T.game.edges.get
  let P (i : Fin T.game.edges.length) := (e i).constraint (σ (e i).src).1 = (σ (e i).dst).2
  have comp : H.unsatEdges σ = Finset.univ.filter fun i => ¬ P i := by
    ext i
    rw [Finset.mem_filter,ConstraintGraph.mem_unsatEdges,satisfies_toGraph_projectionEval_iff,
      and_iff_right (Finset.mem_univ _)]
  have sat : T.satisfied σ = (Finset.univ.filter P).card := by
    rw [satisfied,← game_edges,← card_filter_get]
    simp only [decide_eq_true_eq]
    rfl
  have frac := H.card_mul_unsatFrac σ
  rw [comp,Fintype.card_fin] at frac
  rw [mul_sub,mul_one,frac,eq_sub_iff_add_eq,sat]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_fin] at h
  exact_mod_cast h

theorem complete (h : T.Perfect) : (T.game.toGraph projectionEval).Satisfiable := by
  obtain ⟨proof,view,hpv⟩ := h
  refine ⟨fun y => (view y,proof y),fun k => ?_⟩
  rw [satisfies_toGraph_projectionEval_iff]
  obtain ⟨i,hi,j,hj,he⟩ := (T.mem_edges).mp (List.get_mem T.game.edges k)
  rw [← he]
  exact hpv i hi j hj

theorem sound {δ : ℝ} (ht : 0 < T.tapes) (hq : 0 < T.slots) (h : T.Robust δ) :
    1 - (T.game.toGraph projectionEval).unsatVal ≤ δ := by
  obtain ⟨σ,hσ⟩ := (T.game.toGraph projectionEval).exists_unsatFrac_eq_unsatVal
  have n_pos : (0 : ℝ) < (T.game.edges.length : ℝ) := by
    rw [edges_length]
    exact_mod_cast Nat.mul_pos ht hq
  have key := h (fun y => (σ y).2) (fun y => (σ y).1)
  rw [← edges_length,← satisfied_eq_hits,counted,hσ] at key
  rw [mul_comm δ] at key
  exact le_of_mul_le_mul_left key n_pos

private theorem foldl_bound (l : List (Link m)) (n : ℕ) :
    n ≤ l.foldl (fun n e => max n (max e.src e.dst + 1)) n ∧
      ∀ e ∈ l, max e.src e.dst + 1 ≤ l.foldl (fun n e => max n (max e.src e.dst + 1)) n := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1,h2⟩ := ih (max n (max a.src a.dst + 1))
    refine ⟨(le_max_left _ _).trans h1,fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl|he
    · exact (le_max_right _ _).trans h1
    · exact h2 e he

theorem wellFormed : T.game.WellFormed := by
  intro e he
  have := (foldl_bound T.edges 0).2 e he
  change max e.src e.dst + 1 ≤ T.game.vertices at this
  omega

end General.Compressed.ViewTest

