import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
import Fingerprint

/-! A clause product forces an exact literal match. No separate Booleanity
polynomial is required, even when some assignment values lie outside {0,1}. -/
namespace General.Compressed.ClauseField
open Cslib.Logic.PL Cslib.Complexity

def term {F : Type} [Field F] (h : ℕ → F) (c : Clause ℕ) : F :=
  (c.map fun l => h l.1 - if l.2 then 1 else 0).prod

variable {F : Type} [Field F]

theorem term_zero (h : ℕ → F) (c : Clause ℕ) :
    term h c = 0 ↔ ∃ l ∈ c, h l.1 = if l.2 then 1 else 0 := by
  induction c with
  | nil => simp [term]
  | cons l c ih =>
    change (h l.1 - if l.2 then 1 else 0) * term h c = 0 ↔ _
    rw [mul_eq_zero,sub_eq_zero,ih]
    simp

theorem sat_iff (F : Type) [Field F] (φ : CNF ℕ) :
    φ.Satisfiable ↔ ∃ h : ℕ → F, ∀ c ∈ φ, term h c = 0 := by
  classical
  constructor
  · rintro ⟨σ,hσ⟩
    refine ⟨fun x => if σ x then 1 else 0, fun c hc => (term_zero _ _).mpr ?_⟩
    obtain ⟨l,hl,e⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp hσ c hc)
    exact ⟨l,hl,by rw [e]⟩
  · rintro ⟨h,hh⟩
    refine ⟨fun x => decide (h x = 1), (CNF.eval_eq_true_iff _ _).mpr (fun c hc =>
      (Clause.eval_eq_true_iff _ _).mpr ?_)⟩
    obtain ⟨l,hl,e⟩ := (term_zero _ _).mp (hh c hc)
    refine ⟨l,hl,?_⟩
    rw [e]
    cases l.2 <;> simp

theorem three_iff (F : Type) [Field F] (φ : CNF ℕ) :
    φ ∈ ThreeSAT ↔ (∀ c ∈ φ, c.length ≤ 3) ∧ ∃ h : ℕ → F, ∀ c ∈ φ, term h c = 0 :=
  and_congr_right fun _ => sat_iff F φ

end General.Compressed.ClauseField
