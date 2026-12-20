import DecodeAssignment

/-! Extend the interpolation nodes by one point for each requested bit.
The original clause and quotient reads keep their indices. -/
namespace General.Compressed.LineTest
open Cslib.Complexity Cslib.Logic.PL
variable {F J K : Type} [Field F] {n d I : ℕ} {φ : CNF ℕ}

def Forced.extra (T : Forced F J n d I φ) (req : K → Vec F n) :
    Forced F (J ⊕ K) n d I φ where
  ask x := Sum.elim (T.ask x) req
  accept x z := T.accept x (fun j => z (.inl j))
  yes := T.yes
  no := T.no

end General.Compressed.LineTest

namespace General.Compressed.ClauseField.Layout
open Cslib.Complexity Cslib.Logic.PL LineTest MvPolynomial

variable {F : Type} [Field F] [DecidableEq F] {m b w : ℕ} {φ : CNF ℕ}
    (L : Layout φ b m) (e : Fin b ↪ F) (t : Tags m ↪ F) (req : Fin w → ℕ)
    (u : Read m ⊕ Fin w ↪ F)

noncomputable def withBits :=
  (L.forced e t).extra (fun i => L.variablePoint e t (req i))

def outputBits (σ : Solution φ) : Cube w := fun i => σ.val (req i)

def localBits (u : Read m ⊕ Fin w ↪ F) (p : F → F → F) : Cube w :=
  fun i => decide (p (u (.inr i)) 0 = 1)

theorem identity_bits (width : ∀ c ∈ φ, c.length ≤ 3) (P : Poly F (m+1))
    (hP : P.totalDegree ≤ proofDegree b m) :
    ∃ R : Poly F (m+1), R.totalDegree ≤ errorDegree b m ∧
      ∀ (v : Tape F (m+1)) (p : F → F → F),
        (L.withBits e t req).accept v.1 (fun i => p (u i) 0) →
        (∀ z, Forced.zeroAt u z = 0 →
          word P ((L.withBits e t req).axis u v.1 z) = p z 0) →
        eval v.1 R = 0 ∧
          (R = 0 → ∃ σ, L.extract e t (word P) = some σ ∧
            localBits u p = outputBits req σ) := by
  obtain ⟨R,hR,clauses,eq⟩ := L.residual_at_inputs e t width P hP
  refine ⟨R,hR,fun v p ok agree => ?_⟩
  have node (i) := agree (u i) (Forced.forced_zero u i)
  simp only [Forced.at_node] at node
  constructor
  · apply eq
    have same := funext node
    rw [← same] at ok
    exact ok
  · intro h
    obtain ⟨σ,hs,values⟩ := L.extract_ok e t (word P) (fun c hc => by
      obtain ⟨x,hx⟩ := clauses c hc
      rw [← hx,h,map_zero])
    refine ⟨σ,hs,?_⟩
    funext i
    rw [localBits,outputBits,values,← node (.inr i)]
    rfl

end General.Compressed.ClauseField.Layout
