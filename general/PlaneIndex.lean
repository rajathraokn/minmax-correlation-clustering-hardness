import PlaneCertificate

/-! Select the first derivative which is not identically zero on a line.
Away from its roots this index is determined by the point alone. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def FirstNonzero {K : Type} [Zero K] (u : ℕ → K) (j : ℕ) := u j ≠ 0 ∧ ∀ i < j, u i = 0

theorem first_unique {K : Type} [Zero K] {u : ℕ → K} {i j : ℕ}
    (hi : FirstNonzero u i) (hj : FirstNonzero u j) : i = j := by
  exact le_antisymm (le_of_not_gt fun h => hj.1 (hi.2 j h))
    (le_of_not_gt fun h => hi.1 (hj.2 i h))

theorem select_index (U : ℕ → F → F) (M : ℕ) (low : ∀ i, Low M (U i))
    (start : ∀ x, U 0 x = 0) (nz : ∃ i, ∃ x, U i x ≠ 0) :
    ∃ B : Finset F, B.card ≤ M ∧ ∀ x ∉ B, ∃ j,
      FirstNonzero (fun i => U i x) (j+1) ∧ ∀ y, U j y = 0 := by
  let k := Nat.find nz
  have someValue : ∃ x, U k x ≠ 0 := Nat.find_spec nz
  have first (i) (hi : i < k) (x) : U i x = 0 :=
    Classical.byContradiction fun e => Nat.find_min nz hi ⟨x,e⟩
  have ne : k ≠ 0 := by
    obtain ⟨x,hx⟩ := someValue
    intro e
    rw [e] at hx
    exact hx (start x)
  have fne : U k ≠ (fun _ => 0) := by
    obtain ⟨x,hx⟩ := someValue
    exact fun e => hx (congrFun e x)
  refine ⟨univ.filter fun y => U k y = 0,low_roots (low k) ⟨0,by simp,by simp⟩ fne,?_⟩
  intro x hx
  refine ⟨k-1,?_,first _ (by omega)⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact ⟨fun e => hx (mem_filter.mpr ⟨mem_univ _,e⟩),fun i hi => first i hi x⟩

end General.Compressed.LineTest
