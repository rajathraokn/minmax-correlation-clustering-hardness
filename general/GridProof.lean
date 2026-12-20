import TagBundle
import GridExtend
import GridTable
import NodeCurve

/-! Drop the tag or fix its value on any polynomial, honest or malicious. -/
namespace General.Compressed.ClauseField
open MvPolynomial
variable {F : Type} [Field F] {m : ℕ}

noncomputable def sliceMap (t : F) (i : Fin (m+1)) : Poly F m :=
  Fin.cases (C t) X i

noncomputable def slice (t : F) (P : Poly F (m+1)) : Poly F m := aeval (sliceMap t) P

theorem slice_degree (t : F) (P : Poly F (m+1)) :
    (slice t P).totalDegree ≤ P.totalDegree := by
  have h (i : Fin (m+1)) : (sliceMap t i : Poly F m).totalDegree ≤ 1 := by
    cases i using Fin.cases <;> simp [sliceMap]
  exact (totalDegree_aeval_le_mul h P).trans_eq (Nat.mul_one _)

theorem slice_at (t : F) (P : Poly F (m+1)) (x : Fin m → F) :
    eval x (slice t P) = eval (Fin.cons t x) P := by
  rw [slice,eval_comp]
  have e : (fun i => eval x (sliceMap t i)) = (Fin.cons t x : Fin (m+1) → F) := by
    funext i
    cases i using Fin.cases <;> simp [sliceMap]
  rw [e]

def tailPoint (x : Fin (m+1) → F) : Fin m → F := x ∘ Fin.succ

omit [Field F] in
theorem tail_cons (t : F) (x : Fin m → F) :
    tailPoint (Fin.cons t x) = x := by
  ext j
  simp [tailPoint]

end General.Compressed.ClauseField

/-! A single scalar polynomial stores the assignment and all quotient
certificates on different slices. Only the degree of the honest bundle
sets the code degree. The residual is allowed a larger degree. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL MvPolynomial LineTest

def proofDegree (b m : ℕ) := selectorDegree (m*b) (m*b) + (m+1)
def errorDegree (b m : ℕ) := max (selectorDegree (m*b) (proofDegree b m)) (b+proofDegree b m)

abbrev Tags (m : ℕ) := Option (Fin m)

namespace Layout
variable {F : Type} [Field F] {m b : ℕ} {φ : CNF ℕ} (L : Layout φ b m)
    (e : Fin b ↪ F) (t : Tags m ↪ F)

noncomputable def location (x : Fin m → F) : Read m → (Fin (m+1) → F)
  | .inl j => Fin.cons (t none) (fun i => eval x (L.whereAt e j i))
  | .inr i => Fin.cons (t (some i)) x

def family (A : Poly F m) (Q : Fin m → Poly F m) : Tags m → Poly F m
  | none => A
  | some i => Q i

theorem packed_at (A : Poly F m) (Q : Fin m → Poly F m) (x : Fin m → F) :
    (fun j => word (combine t (family A Q)) (L.location e t x j)) =
      L.replies e A Q x := by
  funext j
  cases j <;> exact eval_combine t.injective _ _ _

theorem read_at (P : Poly F (m+1)) (x : Fin m → F) :
    (fun j => word P (L.location e t x j)) =
      L.replies e (slice (t none) P) (fun i => slice (t (some i)) P) x := by
  funext j
  cases j <;> exact (slice_at _ _ _).symm

theorem perfect (yes : φ ∈ ThreeSAT) :
    ∃ P : Poly F (m+1), P.totalDegree ≤ proofDegree b m ∧
      ∀ x, L.equation e x (fun j => word P (L.location e t x j)) = 0 := by
  obtain ⟨A,Q,ha,hq,h⟩ := L.satisfying e yes
  have bound : ∀ i, (family A Q i).totalDegree ≤ selectorDegree (m*b) (m*b)
    | none => ha.trans (Nat.le_add_right _ _)
    | some i => hq i
  refine ⟨combine t (family A Q),?_,fun x => ?_⟩
  · simpa [Tags,proofDegree] using totalDegree_combine t _ bound
  · rw [L.packed_at]
    exact h x

theorem witness (w : ∀ c ∈ φ, c.length ≤ 3) (P : Poly F (m+1))
    (hP : P.totalDegree ≤ proofDegree b m) :
    ∃ (h : ℕ → F) (R : Poly F (m+1)), R.totalDegree ≤ errorDegree b m ∧
      (∀ c ∈ φ, ∃ x, eval x R = term h c) ∧
      ∀ x, L.equation e (tailPoint x) (fun j => word P (L.location e t (tailPoint x) j)) = 0 →
        eval x R = 0 := by
  let A := slice (t none) P
  let Q := fun i => slice (t (some i)) P
  let R := residual (sides e) (L.selector e A) Q
  refine ⟨L.assignment e A,rename Fin.succ R,?_,?_,?_⟩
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

noncomputable def forced : Forced F (Read m) (m+1) (proofDegree b m) (errorDegree b m) φ where
  ask x := L.location e t (tailPoint x)
  accept x z := L.equation e (tailPoint x) z = 0
  yes h := by
    obtain ⟨P,hP,hx⟩ := L.perfect e t h
    exact ⟨P,hP,fun x => hx (tailPoint x)⟩
  no := L.witness e t

end Layout
end General.Compressed.ClauseField
