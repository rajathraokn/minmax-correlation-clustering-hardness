import Wire
import CslibFrontier.Foundations.Combinatorics.Expander.Reindex
import Mathlib.Data.List.Nodup

/-! Number each incidence by its position in the filtered list of tape-slot pairs. -/
namespace General.Compressed

open Cslib

abbrev Step := ℕ × ℕ × ℕ → ℕ × ℕ

def Numbered (k : ℕ) (step : Step) (ε : ℝ) : Prop :=
  ∀ n : ℕ, ∃ G : RotationMap (Fin n) (Fin k), G.spectralExpansion ≤ ε ∧
    ∀ z : Fin n, ∀ d : Fin k, step (n,z.val,d.val) =
      ((G.rot (z,d)).1.val,(G.rot (z,d)).2.val)

namespace ViewTest
variable {m : ℕ} (T : ViewTest m)

def occurrences (y : ℕ) :=
  (((List.range T.tapes).product (List.range T.slots)).filter fun z => T.atPos z == y)

theorem mem_occurrences (y : ℕ) (z : Pos) :
    z ∈ T.occurrences y ↔ z ∈ T.fiber y := by
  cases z
  simp [occurrences,fiber,positions]

def numbering (y : ℕ) : Fin (T.occurrences y).length ≃ ↥(T.fiber y) where
  toFun i := ⟨(T.occurrences y).get i,(T.mem_occurrences y _).mp (List.get_mem _ _)⟩
  invFun z := ⟨(T.occurrences y).idxOf z.val,
    List.idxOf_lt_length_of_mem ((T.mem_occurrences y _).mpr z.property)⟩
  left_inv i := by
    have nd : (T.occurrences y).Nodup :=
      (List.nodup_range.product List.nodup_range).filter _
    apply Fin.ext
    exact nd.idxOf_getElem i.val i.isLt
  right_inv z := Subtype.ext (List.getElem_idxOf (List.idxOf_lt_length_of_mem
    ((T.mem_occurrences y _).mpr z.property)))

def rotate (step : Step) : Turn := fun z d =>
  let l := T.occurrences (T.atPos z)
  let a := step (l.length,l.idxOf z,d)
  (l.getD a.1 (0,0),a.2)

theorem rotate_realizes {k : ℕ} {step : Step} {ε : ℝ} (h : Numbered k step ε) :
    T.Realizes k (T.rotate step) ε := by
  intro y
  let L := T.occurrences y
  obtain ⟨G,le,eq⟩ := h L.length
  let e := T.numbering y
  refine ⟨G.reindex e,by rwa [RotationMap.spectralExpansion_reindex],?_⟩
  intro z d
  have whereAt : T.atPos z.val = y := (Finset.mem_filter.mp z.property).2
  simp only [rotate,whereAt]
  change (L.getD (step (L.length,(e.symm z).val,d.val)).1 (0,0),
    (step (L.length,(e.symm z).val,d.val)).2) = _
  rw [eq]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (G.rot (e.symm z,d)).1.isLt,
    Option.getD_some]
  rfl

end ViewTest
end General.Compressed
