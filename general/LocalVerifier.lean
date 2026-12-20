import ViewRepair

/-! Local verifier data for the robust PCP reduction. The local view
is represented by a bit string. Only accepting codes need to obey the
soundness bound. A repeated query is counted once per slot. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev ViewInput := CNF ℕ × ℕ × Point
abbrev encViewInput := encProd encCNF (encProd encUnary encPoint)
abbrev AnswerInput := CNF ℕ × ℕ × ℕ × Point
abbrev encAnswerInput := encProd encCNF (encProd encUnary (encProd encUnary encPoint))

/-- The optional error schedule lets alphabet reduction track its additive
loss. The final target defaults to reciprocal soundness. -/
structure LocalVerifier (A C : ℕ)
    (error : CNF ℕ → ℝ := fun φ => 1 / (denominator A C φ : ℝ)) where
  test : ∀ φ : CNF ℕ, ViewTest (bitBudget A C φ)
  accept : CNF ℕ → ℕ → Point → Bool
  read : AnswerInput → Point
  tapes : ComputableInPolyTime (fun φ => (test φ).tapes) encCNF encUnary
  slots : ComputableInPolyTime (fun φ => (test φ).slots) encCNF encUnary
  positive : ∀ φ, 0 < (test φ).tapes ∧ 0 < (test φ).slots
  query : ComputableInPolyTime (fun z : CNF ℕ × ℕ × ℕ => (test z.1).query z.2.1 z.2.2)
    (encProd encCNF (encProd encUnary encUnary)) encUnary
  check : ComputableInPolyTime (fun z : ViewInput => accept z.1 z.2.1 z.2.2)
    encViewInput encBool
  decode : ComputableInPolyTime read encAnswerInput encPoint
  spec : ∀ φ i j x, read (φ,i,j,List.ofFn x) = List.ofFn ((test φ).answer i j x)
  yes : ∀ φ, φ ∈ ThreeSAT → (test φ).HasProof (accept φ)
  no : ∀ φ, φ ∉ ThreeSAT → (test φ).SoundOnViews (accept φ) (error φ)

namespace LocalVerifier
variable {A C : ℕ} (V : LocalVerifier A C)

def repaired (z : AnswerInput) : Point :=
  let (φ,i,j,x) := z
  V.read (φ,i,j,ViewTest.repairWord (wordKey (Finset.univ : Word (bitBudget A C φ)))
    (V.accept φ i) x)

theorem repaired_eq (φ : CNF ℕ) (i j : ℕ) (x : Cube (bitBudget A C φ)) :
    V.repaired (φ,i,j,List.ofFn x) =
      List.ofFn (((V.test φ).totalize (V.accept φ)).answer i j x) := by
  simp only [repaired,ViewTest.repair_word,V.spec,ViewTest.totalize]

theorem repaired_poly
    (labels : ComputableInPolyTime (fun φ => wordKey (Finset.univ : Word (bitBudget A C φ)))
      encCNF encBits) : ComputableInPolyTime V.repaired encAnswerInput encPoint := by
  have z : ComputableInPolyTime (fun a => a) encAnswerInput encAnswerInput := id'
  have fix := ViewTest.repairWord_poly (P := V.accept) labels V.check
  exact V.decode.comp (z.fst'.prod (z.snd'.fst'.prod (z.snd'.snd'.fst'.prod
    (fix.comp (z.fst'.prod (z.snd'.fst'.prod z.snd'.snd'.snd'))))))

end LocalVerifier
end General.Compressed
