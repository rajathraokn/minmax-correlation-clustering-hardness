import PowerWire

/-! The compressed powered step realizes the rotation map of the graph power,
with tuple labels renumbered by their position in `portWords`. -/
namespace General.Compressed

open Cslib

theorem portList_length {k t : ℕ} (a : Fin t → Fin k) : (portList a).length = t := by
  simp [portList]

theorem portList_mem {k t : ℕ} (a : Fin t → Fin k) : portList a ∈ portWords k t := by
  rw [portWords, tuples_mem]
  refine ⟨portList_length a, fun x hx => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact List.mem_range.mpr (a i).isLt

theorem portWords_length (k t : ℕ) : (portWords k t).length = k ^ t := by
  simp [portWords, tuples_length]

theorem portList_idx_lt {k t : ℕ} (a : Fin t → Fin k) :
    (portWords k t).idxOf (portList a) < (portWords k t).length :=
  List.idxOf_lt_length_of_mem (portList_mem a)

/-- The position of a tuple of base ports in the enumeration `portWords`. -/
def portIndex {k t : ℕ} (a : Fin t → Fin k) : Fin (k ^ t) :=
  ⟨(portWords k t).idxOf (portList a), portWords_length k t ▸ portList_idx_lt a⟩

theorem portWords_getD_portIndex {k t : ℕ} (a : Fin t → Fin k) :
    (portWords k t).getD (portIndex a).val [] = portList a := by
  change (portWords k t).getD ((portWords k t).idxOf (portList a)) [] = portList a
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (portList_idx_lt a),
    Option.getD_some]
  exact List.getElem_idxOf (portList_idx_lt a)

theorem portIndex_injective (k t : ℕ) :
    Function.Injective (portIndex : (Fin t → Fin k) → Fin (k ^ t)) := by
  intro a b hab
  have hl : portList a = portList b := by
    rw [← portWords_getD_portIndex a, ← portWords_getD_portIndex b, hab]
  have hf := List.ofFn_injective hl
  funext i
  exact Fin.ext (congrFun hf i)

/-- Tuples of base ports are numbered by their position in `portWords`. -/
noncomputable def portEquiv (k t : ℕ) : (Fin t → Fin k) ≃ Fin (k ^ t) :=
  Equiv.ofBijective portIndex ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨portIndex_injective k t, by simp⟩)

theorem portEquiv_apply (k t : ℕ) (a : Fin t → Fin k) : portEquiv k t a = portIndex a :=
  rfl

theorem portList_snoc {k t : ℕ} (r : Fin t → Fin k) (x : Fin k) :
    portList (Fin.snoc (α := fun _ => Fin k) r x) = portList r ++ [x.val] := by
  rw [portList, portList, List.ofFn_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append]

/-- Folding the clamped walk step along a tuple follows the power rotation map,
pushing the return ports onto the accumulated list. -/
theorem foldl_walkStep {n k : ℕ} {step : Step} (G : RotationMap (Fin n) (Fin k))
    (hG : ∀ z : Fin n, ∀ d : Fin k,
      step (n,z.val,d.val) = ((G.rot (z,d)).1.val,(G.rot (z,d)).2.val))
    (t : ℕ) (z : Fin n) (a : Fin t → Fin k) (acc : List ℕ) :
    (portList a).foldl (walkStep k step n) (z.val, acc) =
      ((RotationMap.powRot G.rot t (z,a)).1.val,
        portList (RotationMap.powRot G.rot t (z,a)).2 ++ acc) := by
  induction t generalizing z acc with
  | zero => simp [portList]
  | succ t ih =>
    have hs : walkStep k step n (z.val, acc) (a 0).val =
        ((G.rot (z, a 0)).1.val, (G.rot (z, a 0)).2.val :: acc) := by
      simp only [walkStep, hG, min_eq_right (Fin.isLt _).le]
    have hl : portList a = (a 0).val :: portList (Fin.tail a) := List.ofFn_succ
    rw [hl, List.foldl_cons, hs, ih, RotationMap.powRot_succ, portList_snoc]
    simp

theorem runWalk_eq {n k : ℕ} {step : Step} (G : RotationMap (Fin n) (Fin k))
    (hG : ∀ z : Fin n, ∀ d : Fin k,
      step (n,z.val,d.val) = ((G.rot (z,d)).1.val,(G.rot (z,d)).2.val))
    (t : ℕ) (z : Fin n) (a : Fin t → Fin k) :
    runWalk k step n z.val (portList a) =
      ((RotationMap.powRot G.rot t (z,a)).1.val,
        portList (RotationMap.powRot G.rot t (z,a)).2) := by
  rw [runWalk, foldl_walkStep G hG, List.append_nil]

theorem powered_numbered {k : ℕ} {step : Step} {ε : ℝ}
    (h : Numbered k step ε) (t : ℕ) : Numbered (k^t) (powered k step t) (ε^t) := by
  intro n
  obtain ⟨G, hle, hG⟩ := h n
  refine ⟨(G.pow t).relabel (portEquiv k t), ?_, ?_⟩
  · rw [RotationMap.spectralExpansion_relabel]
    exact (G.spectralExpansion_pow_le t).trans
      (pow_le_pow_left₀ G.spectralExpansion_nonneg hle t)
  · intro z d
    obtain ⟨a, rfl⟩ := (portEquiv k t).surjective d
    have hw : (portWords k t).getD (portEquiv k t a).val [] = portList a :=
      portWords_getD_portIndex a
    simp only [powered, hw, runWalk_eq G hG]
    rw [RotationMap.rot_relabel, Equiv.symm_apply_apply]
    rfl

end General.Compressed

