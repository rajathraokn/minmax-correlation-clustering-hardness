import TreeBatch
import DirectRun

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m b : ℕ} {X : Type} {ι : X ↪ List Bool} {N M : X → ℕ}

/-- Only the dimension-dependent combinatorial families remain. Their
generation has no input graph. Tests may be repeated or reordered. -/
def CascadeTime (ι : X ↪ List Bool) (N M : X → ℕ) :=
  ∃ K : X → List (List Bits),
    ComputableInPolyTime (fun x => (keysOf (targets (scale (N x)) (M x)),K x)) ι
      (encProd (encList encBits) (encList (encList encBits))) ∧
    ∀ x a, a ∈ K x ↔ ∃ z ∈ probes (scale (N x)) (M x), testKey z = a

theorem base_families (small : 2^m ≤ 2*cutoff b) :
    targets b m = slots (Cube m) (b*b) ∧ probes b m = direct (Cube m) b := by
  cases m with
  | zero => exact ⟨rfl,rfl⟩
  | succ m =>
    rw [pow_succ] at small
    simp [targets,probes,show ¬ cutoff b < 2^m by omega]

theorem direct_time (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) (small : ∀ x, 2^M x ≤ 2*cutoff (scale (N x))) :
    CascadeTime ι N M := by
  refine ⟨fun x => directKeys (M x) (scale (N x)),?_,?_⟩
  · simp_rw [fun x => (base_families (small x)).1]
    exact base_poly size dim pos bound small
  · intro x a
    rw [(base_families (small x)).2]
    exact directKeys_mem _ _ _

private theorem combine_mem (G : Instance m) (b : ℕ) {ks : List (List Bits)}
    (mem : ∀ k, k ∈ ks ↔ ∃ z ∈ probes b m, testKey z = k) (k : List Bits) :
    k ∈ ks ++ treeBatch b m (keysOf (queries G b)) ↔ ∃ z ∈ runTables b G, testKey z = k := by
  have q (a : Bits) : a ∈ keysOf (queries G b) ↔ ∃ X ∈ queries G b, wordKey X = a := by
    simp [keysOf]
  rw [List.mem_append,mem,mem_treeBatch b q]
  simp only [runTables,Finset.mem_union,or_and_right,exists_or]

theorem tables_time (G : ∀ x, Instance (M x))
    (size : ComputableInPolyTime N ι encUnary) (dim : ComputableInPolyTime M ι encUnary)
    (arcs : ComputableInPolyTime (fun x => (G x).edges.map arcData) ι (encList encArcData))
    (pos : ∀ x, 2 ≤ N x) (bound : ∀ x, M x ≤ scale (N x)) (families : CascadeTime ι N M) :
    ComputableInPolyTime (fun x => (N x,makeTables (N x) (G x))) ι
      (encProd encUnary encTables) := by
  obtain ⟨K,hK,mem⟩ := families
  have qs : ComputableInPolyTime (fun φ => keysOf (queries (G φ) (scale (N φ))))
      ι (encList encBits) := by
    simp_rw [← allQueries_eq]
    exact allQueries_poly.comp (arcs.prod hK.fst')
  have trees := treeBatch_poly size dim qs pos bound
  have ks := canon_poly point_compare.rows.rows (listAppend' hK.snd' trees)
  have ps := mapWithInput (f := fun _ => parseTest) ks
    (parseTest_poly.comp (snd ι (encList encBits)))
  simp_rw [fun φ => parseTests_eq _ (combine_mem (G φ) _ (mem φ))] at ps
  exact size.prod ((unary_scale.comp size).prod (arcs.prod (hK.fst'.prod (qs.prod ps))))

end General.Compressed
