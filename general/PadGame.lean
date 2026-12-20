import Growing

namespace General.Compressed

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded

/-- Duplicating left labels and adding unreachable right labels. The
inverse outside the image can be any fixed label of the original game. -/
structure Code (α : Type) (m : ℕ) where
  put : α → Cube m
  get : Cube m → α
  roundtrip : Function.LeftInverse get put

variable {α β : Type} {m : ℕ}

def padGame (L : Code α m) (R : Code β m) (G : Graph (α → β)) : Instance m :=
  ⟨G.vertices,G.edges.map fun e => ⟨e.src,e.dst,R.put ∘ e.constraint ∘ L.get⟩⟩

@[simp] theorem pad_length (L : Code α m) (R : Code β m) (G : Graph (α → β)) :
    (padGame L R G).edges.length = G.edges.length := List.length_map _

private theorem compare {X Y E : Type} [Fintype E] [Nonempty X] [Nonempty Y]
    (G : ConstraintGraph ℕ E X) (H : ConstraintGraph ℕ E Y) (f : Y → X)
    (ok : ∀ σ i, H.Satisfies σ i → G.Satisfies (f ∘ σ) i) :
    G.unsatVal ≤ H.unsatVal := by
  apply H.le_unsatVal_iff.mpr
  intro σ
  refine (G.unsatVal_le (f ∘ σ)).trans ?_
  unfold ConstraintGraph.unsatFrac
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
  intro i hi
  exact H.mem_unsatEdges.mpr (mt (ok σ i) (G.mem_unsatEdges.mp hi))

theorem pad_value [DecidableEq β] (L : Code α m) (R : Code β m) (G : Graph (α → β)) :
    ((padGame L R G).toGraph projectionEval).unsatVal = (G.toGraph projectionEval).unsatVal := by
  let _ : Nonempty α := ⟨L.get (fun _ => false)⟩
  let _ : Nonempty β := ⟨R.get (fun _ => false)⟩
  let e := finCongr (pad_length L R G).symm
  rw [← ConstraintGraph.unsatVal_comap_equiv ((padGame L R G).toGraph projectionEval) e]
  have step (σ : ℕ → Cube m × Cube m) (i : Fin G.edges.length) :
      ((padGame L R G).toGraph projectionEval).Satisfies σ (e i) ↔
      R.put ((G.edges.get i).constraint (L.get (σ (G.edges.get i).src).1)) =
        (σ (G.edges.get i).dst).2 := by
    rw [satisfies_toGraph_projectionEval_iff]
    simp [e,padGame,List.get_eq_getElem]
    rfl
  apply le_antisymm
  · apply compare _ _ (Prod.map L.put R.put)
    intro σ i h
    rw [ConstraintGraph.satisfies_comap,step]
    simp only [Function.comp_apply,Prod.map_fst,Prod.map_snd,L.roundtrip _]
    exact congrArg R.put ((satisfies_toGraph_projectionEval_iff _ _ _).mp h)
  · apply compare _ _ (Prod.map L.get R.get)
    intro σ i h
    rw [ConstraintGraph.satisfies_comap,step] at h
    rw [satisfies_toGraph_projectionEval_iff]
    exact (R.roundtrip _).symm.trans (congrArg R.get h)

end General.Compressed
