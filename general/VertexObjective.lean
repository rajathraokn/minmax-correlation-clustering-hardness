import Output
import Mathlib.Order.Lattice.Nat

/-! Relate the forbidden injection formulation to the minimum over
clusterings of the maximum number of incident disagreements. Isolated
vertices have load zero, including any added by the padding convention. -/
namespace General.Compressed

open Finset
variable (G : Signed) (p : V → ℕ)

open scoped Classical in
noncomputable def disagreements (u : V) := (support G).filter (Bad G p u)

noncomputable def vertexMax := (support G).sup fun u => (disagreements G p u).card

noncomputable def vertexOpt := sInf (Set.range (vertexMax G))

theorem endpoints_of_bad {u v : V} (h : Bad G p u v) : u ∈ support G ∧ v ∈ support G := by
  classical
  have ends (a b : V) (s : Bool) (mem : (a,b,s) ∈ G) : a ∈ support G ∧ b ∈ support G :=
    ⟨mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩)),
      mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,mem,rfl⟩))⟩
  rcases h with ⟨h|h,_⟩ | ⟨h|h,_⟩
  · exact ends _ _ _ h
  · exact (ends _ _ _ h).symm
  · exact ends _ _ _ h
  · exact (ends _ _ _ h).symm

theorem mem_disagreements (u v : V) : v ∈ disagreements G p u ↔ Bad G p u v := by
  classical
  rw [disagreements,mem_filter]
  exact ⟨And.right,fun h => ⟨(endpoints_of_bad G p h).2,h⟩⟩

theorem cost_iff_vertexMax (k : ℕ) : Cost G p k ↔ vertexMax G p ≤ k := by
  rw [vertexMax,Finset.sup_le_iff]
  constructor
  · intro h u _
    by_contra! gt
    obtain ⟨f⟩ : Nonempty (Fin (k+1) ↪ ↥(disagreements G p u)) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,Fintype.card_coe]; exact gt)
    exact h u (fun i => (f i).val) (Subtype.val_injective.comp f.injective)
      (fun i => (mem_disagreements G p _ _).mp (f i).property)
  · intro h u f inj bad
    have hu := (endpoints_of_bad G p (bad 0)).1
    let g : Fin (k+1) → ↥(disagreements G p u) :=
      fun i => ⟨f i,(mem_disagreements G p _ _).mpr (bad i)⟩
    have le := Fintype.card_le_of_injective g (fun _ _ e => inj (congrArg Subtype.val e))
    rw [Fintype.card_fin,Fintype.card_coe] at le
    exact Nat.not_succ_le_self k (le.trans (h u hu))

theorem optimum_exact : Exact G (vertexOpt G) := by
  obtain ⟨a,ha⟩ := Nat.sInf_mem (Set.range_nonempty (vertexMax G))
  refine ⟨⟨a,(cost_iff_vertexMax G a _).mpr ha.le⟩,fun j hj b hb => ?_⟩
  have h : vertexOpt G ≤ vertexMax G b := Nat.sInf_le (Set.mem_range_self b)
  exact hj.not_ge (h.trans ((cost_iff_vertexMax G b j).mp hb))

theorem exact_iff_vertexOpt (k : ℕ) : Exact G k ↔ vertexOpt G = k := by
  constructor
  · intro h
    obtain ⟨⟨a,ha⟩,lo⟩ := optimum_exact G
    obtain ⟨⟨b,hb⟩,hi⟩ := h
    exact le_antisymm (le_of_not_gt fun e => lo _ e b hb) (le_of_not_gt fun e => hi _ e a ha)
  · rintro rfl
    exact optimum_exact G

end General.Compressed
