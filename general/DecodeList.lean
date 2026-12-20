import LineSAT

/-! A single list for all requests, even if some or all heavy words
do not represent solutions. The word at the right vertices determines
the list before any local views are chosen. -/
namespace General.Compressed.LineTest
open Finset Cslib.Complexity Cslib.Logic.PL

variable {W : Type}

def entry : Option W → Finset W
  | none => ∅
  | some w => {w}

theorem extract_list {X : Type} (H : Finset X) (read : X → Option W) :
    ∃ B : Finset W, B.card ≤ H.card ∧
      ∀ x ∈ H, ∀ w, read x = some w → w ∈ B := by
  classical
  refine ⟨H.biUnion (fun x => entry (read x)),?_,?_⟩
  · have h (x) (_ : x ∈ H) : (entry (read x)).card ≤ 1 := by
      cases read x <;> simp [entry]
    simpa using card_biUnion_le_card_mul H (fun x => entry (read x)) 1 h
  · intro x hx w e
    exact mem_biUnion.mpr ⟨x,hx,by simp [e,entry]⟩

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

theorem common_list {τ : ℝ} (ht : 0 < τ)
    (sep : (d : ℝ) ≤ τ^2 / 2 * Fintype.card F)
    (f : Vec F n → F) (read : (Vec F n → F) → Option W) :
    ∃ B : Finset W, (B.card : ℝ) * τ^2 ≤ 2 ∧
      ∀ g ∈ heavy (code F n d) f τ, ∀ w, read g = some w → w ∈ B := by
  obtain ⟨B,hB,h⟩ := extract_list (heavy (code F n d) f τ) read
  exact ⟨B,(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB) (sq_nonneg τ)).trans
    (heavy_bound _ f ht (code_sep sep)),h⟩

end General.Compressed.LineTest
