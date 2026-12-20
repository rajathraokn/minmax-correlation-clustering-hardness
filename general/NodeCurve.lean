import LineVerifier
import Mathlib.LinearAlgebra.Lagrange

/-! Any finite family of prescribed queries can be put on the special
slices. At every other parameter the seed permutation remains invertible. -/
namespace General.Compressed.LineTest
open Finset Cslib.Complexity Cslib.Logic.PL

variable {F J S : Type} [Field F] [Fintype J] [DecidableEq J] {n d I : ℕ}
    {φ : CNF ℕ}

structure Forced (F J : Type) [Field F] (n d I : ℕ) (φ : CNF ℕ) where
  ask : Vec F n → J → Vec F n
  accept : Vec F n → (J → F) → Prop
  yes : φ ∈ ThreeSAT → ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
    ∀ x, accept x (fun j => word P (ask x j))
  no : (∀ c ∈ φ, c.length ≤ 3) → ∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d →
    ∃ (h : ℕ → F) (R : MvPolynomial (Fin n) F), R.totalDegree ≤ I ∧
      (∀ c ∈ φ, ∃ x : Vec F n, MvPolynomial.eval x R = ClauseField.term h c) ∧
      ∀ x, accept x (fun j => word P (ask x j)) → MvPolynomial.eval x R = 0

namespace Forced

variable (T : Forced F J n d I φ) (t : J ↪ F)

noncomputable def axis (x : Vec F n) (y : F) (i : Fin n) :=
  (Lagrange.interpolate univ t (fun j => T.ask x j i)).eval y

theorem at_node (x : Vec F n) (j : J) : T.axis t x (t j) = T.ask x j := by
  funext i
  exact Lagrange.eval_interpolate_at_node _ t.injective.injOn (mem_univ j)

theorem axis_low (x : Vec F n) (i : Fin n) :
    Low (Fintype.card J) (fun y => T.axis t x y i) := by
  refine ⟨Lagrange.interpolate univ t (fun j => T.ask x j i),?_,fun _ => rfl⟩
  apply Polynomial.natDegree_le_of_degree_le
  rw [← card_univ]
  exact (Lagrange.degree_interpolate_lt _ t.injective.injOn).le

noncomputable def zeroAt (t : J ↪ F) (x : F) := (Lagrange.nodal univ t).eval x

omit [DecidableEq J] in
theorem forced_zero (j : J) : zeroAt t (t j) = 0 :=
  Lagrange.eval_nodal_at_node (mem_univ _)

noncomputable def nodes (r : S ↪ F) (disj : ∀ s j, r s ≠ t j) :
    Nodes F S n d (Fintype.card J) I φ where
  a := T.axis t
  k := zeroAt t
  r := r
  inject := r.injective
  generic s := Lagrange.eval_nodal_not_at_node (fun j _ => disj s j)
  curve := T.axis_low t
  scale := ⟨Lagrange.nodal univ t, by simp [Lagrange.natDegree_nodal], fun _ => rfl⟩
  check x v := T.accept x (fun j => v ⟨t j,forced_zero t j⟩)
  encode h := by
    obtain ⟨P,hP,hx⟩ := T.yes h
    exact ⟨P,hP,fun x => by simpa only [at_node] using hx x⟩
  residual w P hP := by
    obtain ⟨h,R,hR,hc,he⟩ := T.no w P hP
    exact ⟨h,R,hR,hc,fun x hx => he x (by simpa only [at_node] using hx)⟩

end Forced
end General.Compressed.LineTest
