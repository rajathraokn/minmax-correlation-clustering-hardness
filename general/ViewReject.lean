import ViewTest

/-! The empty-accepting-view branch. When no local view is accepting, the
reduction still has to output some game of small value. -/
namespace General.Compressed

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded Turing.MultiTapeTM ComputableInPolyTime

/-- A fixed rejecting game for the branch with no accepting view. It has one
parallel edge `0 → 1` for each right label `y`, and that edge projects every
left label to `y`. One right label at vertex `1` satisfies at most one edge,
so the value is at most `2^{-m}`. The edges are just the sorted cube, so the
game is easy to output uniformly. -/
def rejectGame (m : ℕ) : Instance m :=
  ⟨2,(bits (Finset.univ : Word m)).map fun y => ⟨0,1,fun _ => y⟩⟩

private theorem bits_length (m : ℕ) : (bits (Finset.univ : Word m)).length = 2^m := by
  have univ : (bits (Finset.univ : Word m)).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (ordered_mem.mpr (Finset.mem_univ x))
  have nd : (bits (Finset.univ : Word m)).Nodup := ordered_nd
  rw [← List.toFinset_card_of_nodup nd,univ,Finset.card_univ]
  simp

theorem rejectGame_sound (m : ℕ) :
    1 - ((rejectGame m).toGraph projectionEval).unsatVal ≤ 1 / (2^m : ℝ) := by
  classical
  let G := (rejectGame m).toGraph projectionEval
  have len : ((rejectGame m).edges.length : ℝ) = 2^m := by
    simp [rejectGame,bits_length]
  have get (i : Fin (rejectGame m).edges.length) : (rejectGame m).edges.get i =
      ⟨0,1,fun _ => (bits (Finset.univ : Word m))[i.1]'(by simpa [rejectGame] using i.2)⟩ := by
    rw [List.get_eq_getElem]
    exact List.getElem_map _
  rw [sub_le_comm,G.le_unsatVal_iff]
  intro σ
  have frac := G.card_mul_unsatFrac σ
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
    fun i => G.Satisfies σ i
  have sat : (Finset.univ.filter fun i => G.Satisfies σ i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi j hj => ?_
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,G,
      satisfies_toGraph_projectionEval_iff] at hi hj
    rw [get] at hi hj
    dsimp only at hi hj
    exact Fin.ext (by simpa using (ordered_nd.getElem_inj_iff).mp (hi.trans hj.symm))
  have uns : G.unsatEdges σ = Finset.univ.filter fun i => ¬G.Satisfies σ i := by
    ext i
    simp [ConstraintGraph.mem_unsatEdges]
  rw [Finset.card_univ,Fintype.card_fin] at h
  rw [Fintype.card_fin,uns,len] at frac
  have bound : ((rejectGame m).edges.length : ℝ) ≤
      (Finset.univ.filter fun i => ¬G.Satisfies σ i).card + 1 := by
    exact_mod_cast (by omega)
  rw [len,← frac] at bound
  have pos : (0 : ℝ) < 2^m := by positivity
  rw [sub_le_iff_le_add]
  calc (1 : ℝ) = 2^m / 2^m := (div_self pos.ne').symm
    _ ≤ (2^m * G.unsatFrac σ + 1) / 2^m := by gcongr
    _ = G.unsatFrac σ + 1 / 2^m := by field_simp

private theorem rejectGame_arcs (m : ℕ) :
    (rejectGame m).edges.map arcData =
      (wordKey (Finset.univ : Word m)).map fun w =>
        (0,1,(wordKey (Finset.univ : Word m)).map fun v => (v,w)) := by
  simp [rejectGame,arcData,wordKey,Function.comp_def]

/-- The rejecting game is output in polynomial time from the sorted cube. -/
theorem rejectGame_poly {α : Type} {enc : α ↪ List Bool} (m : α → ℕ)
    (cube : ComputableInPolyTime (fun x => wordKey (Finset.univ : Word (m x))) enc encBits) :
    ComputableInPolyTime (fun x => (rejectGame (m x)).edges.map arcData)
      enc (encList encArcData) := by
  simp_rw [rejectGame_arcs]
  refine mapWithInput cube ((const 0).prod ((const 1).prod ?_))
  exact mapWithInput (cube.comp (fst enc encPoint))
    ((snd (encProd enc encPoint) encPoint).prod (fst (encProd enc encPoint) encPoint).snd')

end General.Compressed

