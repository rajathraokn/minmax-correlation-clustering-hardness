import Advance
import ProductSource
import SmallValue

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {m b i d A C : ℕ}

theorem layers_length (b m : ℕ) : (layers b m).length = m - startLevel b m := by
  simp [layers]

theorem stage_at (hi : i ≤ (layers b m).length) :
    ((layers b m).take i).foldl advance (stage b (startLevel b m)) =
      stage b (startLevel b m + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.take_succ_eq_append_getElem hi,List.foldl_append,ih (Nat.le_of_succ_le hi)]
    have cut : startLevel b m ≤ m := min_le_left _ _
    have lt : startLevel b m + i < m := by rw [layers_length] at hi; omega
    have eq : (layers b m)[i] = layer b (startLevel b m + i) := by
      simp only [layers,List.getElem_map,List.getElem_drop,List.getElem_range]
    rw [eq,List.foldl_cons,List.foldl_nil,advance_eq (start_big (Nat.le_add_right _ _) lt),Nat.add_assoc]

theorem stage_full (b m : ℕ) :
    (layers b m).foldl advance (stage b (startLevel b m)) = stage b m := by
  have h := stage_at (b := b) (m := m) le_rfl
  rw [List.take_length,layers_length,Nat.add_sub_of_le (show startLevel b m ≤ m from min_le_left _ _)] at h
  exact h

variable {X : Type} {ι : X ↪ List Bool} {N M : X → ℕ}

theorem cascade_poly (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => stage (scale (N x)) (M x)) ι encFamilies := by
  obtain ⟨K,hK,kmem⟩ := start_time size dim pos bound
  have initial : ComputableInPolyTime
      (fun x => stage (scale (N x)) (startLevel (scale (N x)) (M x))) ι encFamilies := by
    have ks := canon_poly point_compare.rows.rows hK.snd'
    simp_rw [fun x => canon_eq (hf := test_inj) (kmem x)] at ks
    exact hK.fst'.prod ks
  have run := foldl' (step := advance) (layers_poly size dim pos bound) initial advance_poly
    (stage_bound size) (by
      intro x i hi
      rw [stage_at hi]
      apply stage_space (pos x)
      rw [layers_length] at hi
      have h : startLevel (scale (N x)) (M x) ≤ M x := min_le_left _ _
      exact le_trans (by omega) (bound x))
  simp_rw [stage_full] at run
  exact run

theorem cascade_time (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) : CascadeTime ι N M :=
  ⟨fun x => (testList (probes (scale (N x)) (M x))).map testKey,
    cascade_poly size dim pos bound,by intro x a; simp⟩

/-- A single polynomial-time graph map for all such game families.
The only machine inputs required are the unary padding and dimension,
and the projection tables with their unary endpoints. -/
theorem uniform_graph (G : ∀ x, Instance (M x))
    (size : ComputableInPolyTime N ι encUnary) (dim : ComputableInPolyTime M ι encUnary)
    (arcs : ComputableInPolyTime (fun x => (G x).edges.map arcData) ι (encList encArcData))
    (pos : ∀ x, 2 ≤ N x) (bound : ∀ x, M x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => (N x,runGraph (N x) (G x))) ι encoding := by
  have time := tables_time G size dim arcs pos bound (cascade_time size dim pos bound)
  have eq (x : X) : runGraph (N x) (G x) = back (assemble (makeTables (N x) (G x))) := by
    rw [makeTables,assemble_eq,back_correct]
    rfl
  simp_rw [eq]
  exact size.prod (back_poly.comp (assemble_poly.comp time.snd'))

/-- Only the single-copy source and its running time remain to be supplied. -/
theorem base_hardness (S : BaseGames A C d)
    (size : ComputableInPolyTime S.N encCNF encUnary)
    (dim : ComputableInPolyTime S.dim encCNF encUnary)
    (arcs : ComputableInPolyTime (fun φ =>
      (padGame (S.L φ) (S.R φ) (S.game φ)).edges.map arcData) encCNF (encList encArcData))
    (L : Set Padded) (good : ∀ x, Low x → x ∈ L)
    (bad : ∀ x : Padded, ∀ k : ℕ, 1 < k → Sparse x.2 k → Exact x.2 k →
      let n := paddedOrder x.1 x.2
      Real.sqrt (Real.logb 2 n / Real.logb 2 (Real.logb 2 n)) ≤
        Real.sqrt (4 * ((2*(d * sourceRounds C)+80 : ℕ) : ℝ)) * k → x ∉ L) :
    NPHard encoding L :=
  let P := (S.repeat S.smallValue).source
  let width : ComputableInPolyTime P.dim encCNF encUnary :=
    unary_mul' (const (sourceRounds C)) dim
  let time := uniform_graph P.game size width (S.product_poly S.smallValue size dim arcs) P.pos P.dim_le
  implementation_hardness P (concretePlan P) (S.repeat S.smallValue).four
    (fun φ => runGraph (P.N φ) (P.game φ)) (fun _ => generated_same _ _) time L good bad

end General.Compressed
