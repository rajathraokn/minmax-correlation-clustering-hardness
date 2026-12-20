import GridProof
import DecodeMass

/-! A designated input variable is read on the assignment slice,
independent of the clause tape and of every other requested variable.
Threshold at exactly one, also on non-Boolean field assignments. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL MvPolynomial LineTest

abbrev Solution (φ : CNF ℕ) := {σ : ℕ → Bool // φ.eval σ = true}

variable {F : Type} [Field F] [DecidableEq F] {m b : ℕ} {φ : CNF ℕ}

def toBool (h : ℕ → F) (x : ℕ) := decide (h x = 1)

theorem toBool_ok (h : ℕ → F) (hh : ∀ c ∈ φ, term h c = 0) :
    φ.eval (toBool h) = true := by
  refine (CNF.eval_eq_true_iff _ _).mpr fun c hc => (Clause.eval_eq_true_iff _ _).mpr ?_
  obtain ⟨l,hl,e⟩ := (term_zero _ _).mp (hh c hc)
  refine ⟨l,hl,?_⟩
  rw [toBool,e]
  cases l.2 <;> simp

namespace Layout
variable (L : Layout φ b m) (e : Fin b ↪ F) (t : Tags m ↪ F)

def variablePoint (v : ℕ) : Vec F (m+1) :=
  Fin.cons (t none) (fun i => e (L.addr v i))

def extract (g : Vec F (m+1) → F) : Option (Solution φ) :=
  let σ := toBool (fun v => g (L.variablePoint e t v))
  if h : φ.eval σ = true then some ⟨σ,h⟩ else none

omit [DecidableEq F] in
theorem read_assignment (P : Poly F (m+1)) :
    (fun v => word P (L.variablePoint e t v)) = L.assignment e (slice (t none) P) := by
  funext v
  exact (slice_at _ _ _).symm

theorem extract_ok (g : Vec F (m+1) → F)
    (sat : ∀ c ∈ φ, term (fun v => g (L.variablePoint e t v)) c = 0) :
    ∃ σ, L.extract e t g = some σ ∧
      ∀ v, σ.val v = decide (g (L.variablePoint e t v) = 1) := by
  have eq := toBool_ok _ sat
  exact ⟨⟨_,eq⟩,by simp [extract,eq],fun _ => rfl⟩

omit [DecidableEq F] in
theorem residual_at_inputs (w : ∀ c ∈ φ, c.length ≤ 3) (P : Poly F (m+1))
    (hP : P.totalDegree ≤ proofDegree b m) :
    ∃ R : Poly F (m+1), R.totalDegree ≤ errorDegree b m ∧
      (∀ c ∈ φ, ∃ x, eval x R = term (fun i => word P (L.variablePoint e t i)) c) ∧
      ∀ x, L.equation e (tailPoint x) (fun j => word P (L.location e t (tailPoint x) j)) = 0 →
        eval x R = 0 := by
  rw [L.read_assignment]
  let A := slice (t none) P
  let Q := fun i => slice (t (some i)) P
  let R := residual (sides e) (L.selector e A) Q
  refine ⟨rename Fin.succ R,?_,?_,?_⟩
  · refine (totalDegree_rename_le _ _).trans (residual_degree (b := b) ?_
      (L.selector_degree e A ((slice_degree _ _).trans hP))
      (fun i => (slice_degree _ _).trans hP))
    intro i
    simp [sides]
  · intro c hc
    obtain ⟨x,hx⟩ := L.at_clause e w A Q c hc
    refine ⟨Fin.cons 0 x,?_⟩
    rw [eval_rename]
    change eval (tailPoint (Fin.cons 0 x)) R = _
    rw [tail_cons]
    exact hx
  · intro x hx
    rw [L.read_at] at hx
    rw [eval_rename]
    exact (L.equation_eval e A Q (tailPoint x)).trans hx

end Layout
end General.Compressed.ClauseField
