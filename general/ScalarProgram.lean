import AnswerCost

/-! To compile all compressed outputs we need only a circuit deciding
acceptance, on the q³ bits of a view. No answers are required of it. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure AcceptProgram (k e A C : ℕ) where
  code : TapeKey → NandCode
  machine : ComputableInPolyTime code encTapeKey encNand
  valid : ∀ φ, ∀ i < (outerTable k A C φ).test.tapes, NandCode.WF (code (φ,i))
  inputs : ∀ φ, ∀ i < (outerTable k A C φ).test.tapes,
    (code (φ,i)).1 = width (modulus k A C φ)
  accept : ∀ φ, ∀ i < (outerTable k A C φ).test.tapes, ∀ x : Cube (code (φ,i)).1,
    NandCode.output (code (φ,i)) x = (outerTable k A C φ).check i (List.ofFn x)
  size : ∀ φ, ∀ i < (outerTable k A C φ).test.tapes,
    NandCode.wires (code (φ,i)) ≤ (side (paddedSize A C φ))^e

variable {a e d b : ℕ} (P : OnePassPlan (compilerPower (answerPower (5+a*2) e)) d b)
    (test : ∀ φ, LineHyp a (paddedSize P.A P.C φ))
    (E : AcceptProgram (5+a*2) e P.A P.C)

def alphabet (φ : CNF ℕ) :=
  fieldSize (width (modulus (5+a*2) P.A P.C φ)) (2*listRate P.A P.C P.D φ)

theorem alphabet_time : ComputableInPolyTime (alphabet P) encCNF encUnary :=
  fieldSize_poly (width_time (scalarPrime_time _ P.A P.C))
    (unary_mul' (const 2) (listRate_poly P.A P.C P.D))

theorem alphabet_pos (φ : CNF ℕ) : 0 < alphabet P φ := (fieldSize_bounds _ _).1.pos

def compiled (z : TapeKey) :=
  let k := 5+a*2
  answerCode (E.code z) (modulus k P.A P.C z.1) (dim (paddedSize P.A P.C z.1))
    (slices k P.A P.C z.1) (alphabet P z.1)

theorem compiled_time : ComputableInPolyTime (compiled P E) encTapeKey encNand := by
  have p := fst encCNF encUnary
  exact answerCode_time E.machine ((scalarPrime_time (5+a*2) P.A P.C).comp p)
    ((dim_time P.A P.C).comp p) ((rows_time (5+a*2) P.A P.C).comp p)
    ((alphabet_time P).comp p) (fun z => alphabet_pos P z.1)

theorem compiled_cost (φ : CNF ℕ) (i : ℕ)
    (hi : i < (outerTable (5+a*2) P.A P.C φ).test.tapes) :
    NandCode.wires (compiled P E (φ,i)) ≤ (P.logN φ)^answerPower (5+a*2) e := by
  have h := P.logN_large φ
  have p : 0 < P.logN φ := by omega
  obtain ⟨q,s,w⟩ := scalar_cost (5+a*2) e (padded_four P.A P.C φ)
  exact answer_cost _ h q s w (field_cost h w (P.twice_list φ))
    ((E.size φ i hi).trans (Nat.pow_le_pow_right p (Nat.le_add_left _ _)))

theorem liftPower (φ : CNF ℕ) :
    (P.logN φ)^localPower (5+a*2) e ≤ (P.logN φ)^answerPower (5+a*2) e :=
  Nat.pow_le_pow_right (by have := P.logN_large φ; omega) (by unfold answerPower; omega)

set_option maxHeartbeats 800000 in
noncomputable def scalarProgram : ViewProgram P (uniformOuter a P.A P.C test) where
  code := compiled P E
  port z := answerPort (E.code z) (modulus (5+a*2) P.A P.C z.1)
  machine := compiled_time P E
  ports := answerPort_time (q := fun z : TapeKey => modulus (5+a*2) P.A P.C z.1) E.machine
    ((scalarPrime_time (5+a*2) P.A P.C).comp (fst encCNF encUnary))
  width φ := (scalar_cost (5+a*2) e (padded_four P.A P.C φ)).2.2.trans (liftPower P φ)
  slots φ := (scalar_cost (5+a*2) e (padded_four P.A P.C φ)).2.1.trans (liftPower P φ)
  size := compiled_cost P E
  spec φ i hi := scalar_program (5+a*2) φ (padded_four P.A P.C φ)
    (paddedSize_length P.A P.C φ) i _ (alphabet P φ) (alphabet_pos P φ) (E.code (φ,i))
    (E.valid φ i hi) (E.inputs φ i hi) (E.accept φ i hi)

end General.Compressed.ClauseField
