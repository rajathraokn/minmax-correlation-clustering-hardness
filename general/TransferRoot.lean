import Growing
import Runtime
import CslibFrontier.Computability.Complexity.Problems.ThreeSAT

/-! Conditional complexity statement. A fixed-alphabet PCP cannot fill
these hypotheses. In particular a bound on vertex count does not fill
the Turing machine hypothesis. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

abbrev Padded := ℕ × Signed
abbrev encoding := encProd encUnary encG

/-- Only the total number of padded vertices enters the promise. In
particular, the source-dependent target cost is not part of the input. -/
def High (D : ℕ) (x : Padded) :=
  ∃ k, RootGap D (paddedOrder x.1 x.2) k ∧ Exact x.2 k ∧ Sparse x.2 k

def Low (x : Padded) := Exact x.2 1 ∧ ∃ k, Sparse x.2 k

theorem incompatible {D : ℕ} {x : Padded} (yes : Low x) : ¬ High D x := by
  rintro ⟨k,gap,cost,_⟩
  obtain ⟨p,h⟩ := yes.1.1
  exact cost.2 1 gap.1 p h

/-- Quantitative input and its promise. Source length N may include
polynomial padding to deal with finitely many short formulas. -/
structure Source (d : ℕ) where
  N : CNF ℕ → ℕ
  dim : CNF ℕ → ℕ
  game : ∀ φ, Instance (dim φ)
  pos : ∀ φ, 2 ≤ N φ
  dim_le : ∀ φ, dim φ ≤ scale (N φ)
  edges : ∀ φ, (game φ).edges.length ≤ (N φ)^d
  yes : ∀ φ, φ ∈ ThreeSAT → ((game φ).toGraph projectionEval).Satisfiable
  no : ∀ φ, φ ∉ ThreeSAT → SoundAt (scale (N φ)) (game φ)

variable {d : ℕ} (S : Source d)

/-- An implementation may choose any valid enumerations and names. -/
structure Plan where
  tests : ∀ φ, Finset (Probe (Cube (S.dim φ)) (scale (S.N φ)))
  valid : ∀ φ, Ready (S.N φ) (S.game φ) (tests φ)
  names : ∀ φ, Names (S.dim φ)

theorem plan_exists : Nonempty (Plan S) := by
  choose T h using fun φ => exists_ready (S.game φ) (S.pos φ) (S.dim_le φ)
  exact ⟨T,h,fun φ => (Finite.equivFin (Bool × Word (S.dim φ))).toEmbedding.trans
    ⟨Fin.val,Fin.val_injective⟩⟩

noncomputable def emitGraph (P : Plan S) (φ : CNF ℕ) : Padded :=
  (S.N φ,build (P.names φ) (S.game φ) (P.tests φ))

/-- Conditional only. The inputs needed for a full machine result are
a growing-gap source and a polynomial-time implementation of the map. -/
theorem conditional_hardness (P : Plan S)
    (time : ComputableInPolyTime (emitGraph S P) encCNF encoding)
    (L : Set Padded) (good : ∀ x, Low x → x ∈ L)
    (bad : ∀ x, High (2*d+80) x → x ∉ L) :
    NPHard encoding L := by
  refine ThreeSAT_npHard.trans ⟨emitGraph S P,time,?_⟩
  intro φ
  obtain ⟨_,_,sp,rate,yes,no⟩ := growing (S.pos φ) (S.dim_le φ) (S.edges φ)
    (P.valid φ) (P.names φ)
  constructor
  · intro h
    exact good (emitGraph S P φ) ⟨yes (S.yes φ h),scale (S.N φ)+1,sp⟩
  · intro mem
    by_contra hn
    exact bad (emitGraph S P φ) ⟨scale (S.N φ)+1,rate,no (S.no φ hn),sp⟩ mem

end General.Compressed
