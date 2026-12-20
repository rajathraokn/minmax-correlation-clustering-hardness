import LastStage

/-! Uniform outer tests before the view length fits the final budget.
The machines work on individual views, including at the intermediate width. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure OuterTest (m : CNF ℕ → ℕ) (error : CNF ℕ → ℝ) where
  test : ∀ φ, ViewTest (m φ)
  accept : CNF ℕ → ℕ → Point → Bool
  read : AnswerInput → Point
  dim : ComputableInPolyTime m encCNF encUnary
  tapes : ComputableInPolyTime (fun φ => (test φ).tapes) encCNF encUnary
  slots : ComputableInPolyTime (fun φ => (test φ).slots) encCNF encUnary
  positive : ∀ φ, 0 < (test φ).tapes ∧ 0 < (test φ).slots
  query : ComputableInPolyTime (fun z : CNF ℕ × Pos => (test z.1).atPos z.2)
    (encProd encCNF encPos) encUnary
  check : ComputableInPolyTime (fun z : ViewInput => accept z.1 z.2.1 z.2.2)
    encViewInput encBool
  decode : ComputableInPolyTime read encAnswerInput encPoint
  spec : ∀ φ i j x, read (φ,i,j,List.ofFn x) = List.ofFn ((test φ).answer i j x)
  yes : ∀ φ, φ ∈ ThreeSAT → (test φ).HasProof (accept φ)
  no : ∀ φ, φ ∉ ThreeSAT → (test φ).SoundOnViews (accept φ) (error φ)

def LocalVerifier.outer {A C : ℕ} {δ : CNF ℕ → ℝ} (V : LocalVerifier A C δ) :
    OuterTest (bitBudget A C) δ :=
  ⟨V.test,V.accept,V.read,bitBudget_poly A C,V.tapes,V.slots,V.positive,
    V.query,V.check,V.decode,V.spec,V.yes,V.no⟩

def listRate (A C D : ℕ) (φ : CNF ℕ) := (stageRate A C 0 φ)^(D+2)

theorem listRate_poly (A C D : ℕ) : ComputableInPolyTime (listRate A C D) encCNF encUnary :=
  (unary_pow (D+2)).comp (stageRate_poly A C 0)

noncomputable def OuterTest.wiring {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ}
    (V : OuterTest m δ) (A C D : ℕ) :=
  regularWiring V.test V.tapes V.slots V.query (listRate_poly A C D)

end General.Compressed
