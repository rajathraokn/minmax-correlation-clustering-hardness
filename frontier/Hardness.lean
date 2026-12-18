import CslibFrontier.Computability.Complexity.Problems.ThreeExactCoverRegular.Basic
import CslibFrontier.Computability.Complexity.Problems.OneInThreeSAT.Reduction
import Time
import Exact

/-! Concrete polynomial-time many-one hardness on the CSLib multitape Turing model.
The source is the composition through the always-regular exact-cover reduction.
We never have to test a promise, repair an input, or compute an optimum. -/

namespace Astra.Frontier
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Astra.Ordered
open Cslib.Complexity.ThreeExactCoverRegular

def fromCNF (φ : CNF Nat) := Ordered.reduce (reduce3Reg φ)

theorem fromCNF_poly : ComputableInPolyTime fromCNF encCNF encMatrix :=
  reduce_poly.comp computableInPolyTime_reduce3Reg

theorem fromCNF_gap (φ : CNF Nat) : Complete (fromCNF φ) ∧
    (φ ∈ PositiveOneInExactThreeSATThree → opt (fromCNF φ) = 2) ∧
    (φ ∉ PositiveOneInExactThreeSATThree → opt (fromCNF φ) = 3) := by
  obtain ⟨nd,ts,freq,dense,_,size⟩ := reduce3Reg_always_regular φ
  have reg : Regular (reduce3Reg φ) := ⟨nd,ts,freq,dense,by omega⟩
  have iff : φ ∈ PositiveOneInExactThreeSATThree ↔ Exact (reduce3Reg φ) := by
    rw [← reduce3Reg_mem_iff, exact_iff_finset]
    simp only [ThreeExactCoverRegular, Set.mem_ofPred_eq, IsExactCover]
    exact ⟨fun h => h.2.2.2, fun h => ⟨nd,ts,freq,h⟩⟩
  obtain ⟨complete,_,yes,no⟩ := reg.gap
  exact ⟨complete,fun h => yes (iff.mp h),fun h => no (mt iff.mpr h)⟩

/-- Every separator of the two optimum values is NP-hard. Its behavior on
malformed matrices and on other optimum values can be arbitrary. -/
theorem gap_hard (A : Set Astra.Matrix)
    (yes : ∀ G, Complete G → opt G = 2 → G ∈ A)
    (no : ∀ G, Complete G → opt G = 3 → G ∉ A) : NPHard encMatrix A := by
  refine PositiveOneInExactThreeSATThree_npHard.trans ⟨fromCNF,fromCNF_poly,?_⟩
  intro φ
  obtain ⟨valid,hyes,hno⟩ := fromCNF_gap φ
  exact ⟨fun h => yes _ valid (hyes h), fun h => by
    by_contra hn
    exact no _ valid (hno hn) h⟩

theorem complete_minmax_npHard :
    NPHard encMatrix {G : Astra.Matrix | Complete G ∧ opt G ≤ 2} := by
  apply gap_hard
  · intro G valid h
    exact ⟨valid, h.le⟩
  · intro G _ h hmem
    have le : opt G ≤ 2 := hmem.2
    omega

/-- A deterministic polynomial-time upper estimate with rational approximation
factor strictly below 3/2 collapses P and NP on every encoded input type. -/
theorem approx_implies_P_eq_NP (a d : Nat) (ratio : 2*a < 3*d)
    (value : Astra.Matrix → Nat) (poly : ComputableInPolyTime value encMatrix encNat)
    (bound : ∀ G, Complete G → opt G ≤ value G ∧ value G * d ≤ opt G * a)
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  let A : Set Astra.Matrix := {G | value G = 2}
  have hard : NPHard encMatrix A := by
    apply gap_hard
    · intro G valid h
      obtain ⟨lo,hi⟩ := bound G valid
      rw [h] at lo hi
      change value G = 2
      by_contra hn
      have := Nat.mul_le_mul_right d (show 3 ≤ value G by omega)
      omega
    · intro G valid h mem
      have eq : value G = 2 := mem
      have := (bound G valid).1
      omega
  have dec : A ∈ P encMatrix := by
    refine mem_P.mpr ⟨fun G => value G == 2,?_,fun G => beq_iff_eq.symm⟩
    exact ComputableInPolyTime.beq poly (ComputableInPolyTime.const 2)
  exact P_subset_NP.antisymm fun L h => (hard enc L h).mem_P dec

end Astra.Frontier

#print axioms Astra.Frontier.gap_hard
#print axioms Astra.Frontier.complete_minmax_npHard

#print axioms Astra.Frontier.approx_implies_P_eq_NP
