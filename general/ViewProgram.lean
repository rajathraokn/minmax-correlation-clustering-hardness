import FirstBudget
import FirstMachine
import FirstSpec

/-! A circuit for the compressed test on the view alone suffices.
All ports produced by regularization share the same answer circuit. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

theorem NandCode.Evaluates.spread {m w i : ℕ} {c : NandCode}
    {port : ℕ → ℕ → ℕ} {T : ViewTest m} {ok : ℕ → Point → Bool}
    (h : NandCode.Evaluates c port w T ok i) {D : ℕ} (hd : 0 < D) (turn : Turn) :
    NandCode.Evaluates c (fun j => port (j / D)) w (T.spread D turn) ok i where
  valid := h.valid
  inputs := h.inputs
  accept := h.accept
  bound _ hj := h.bound _ ((Nat.div_lt_iff_lt_mul hd).mpr hj)
  answer x y e _ hj := h.answer x y e _ ((Nat.div_lt_iff_lt_mul hd).mpr hj)

variable {a d b : ℕ} (P : OnePassPlan (compilerPower a) d b)
    {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ} (V : OuterTest m δ)

abbrev TapeKey := CNF ℕ × ℕ
abbrev encTapeKey := encProd encCNF encUnary

structure ViewProgram where
  code : TapeKey → NandCode
  port : TapeKey → ℕ → ℕ → ℕ
  machine : ComputableInPolyTime code encTapeKey encNand
  ports : ComputableInPolyTime (fun z : TapeKey × Pos => port z.1 z.2.1 z.2.2)
    (encProd encTapeKey encPos) encUnary
  width : ∀ φ, m φ ≤ (P.logN φ)^a
  slots : ∀ φ, (V.test φ).slots ≤ (P.logN φ)^a
  size : ∀ φ, ∀ i < (V.test φ).tapes, NandCode.wires (code (φ,i)) ≤ (P.logN φ)^a
  spec : ∀ φ, ∀ i < (V.test φ).tapes, NandCode.Evaluates (code (φ,i)) (port (φ,i))
    (P.bitsNeeded m φ) ((P.compact V).test φ) (V.accept φ) i

namespace ViewProgram
variable {P V} (E : ViewProgram P V)

noncomputable def route (x : TapeKey) (j : ℕ) := E.port x (j / (P.links V).degree x.1)

theorem route_time : ComputableInPolyTime (fun z : TapeKey × Pos =>
    E.route z.1 z.2.1 z.2.2) (encProd encTapeKey encPos) encUnary := by
  have x := fst encTapeKey encPos
  have p := snd encTapeKey encPos
  exact E.ports.comp (x.prod ((unary_div' p.fst' ((P.links V).cost.comp x.fst')).prod p.snd'))

def copies (m : CNF ℕ → ℕ) (φ : CNF ℕ) := m φ + 1

theorem copies_time (V : OuterTest m δ) : ComputableInPolyTime (copies m) encCNF encUnary :=
  unary_add' V.dim (const 1)

theorem suffix (P : OnePassPlan (compilerPower a) d b) (V : OuterTest m δ) (φ : CNF ℕ) : m φ ≤ ((P.links V).test φ).slots * copies m φ := by
  have pos : 0 < ((P.links V).test φ).slots :=
    Nat.mul_pos ((P.compact V).positive φ).2 ((P.links V).positive φ)
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ pos)

noncomputable def check (φ : CNF ℕ) (i : ℕ) := NandCode.firstCheck (E.code (φ,i))
  ((P.links V).test φ).slots (copies m φ) (P.bitsNeeded m φ) (m φ) (E.route (φ,i))

theorem check_time : ComputableInPolyTime (fun z : TapeKey => E.check z.1 z.2)
    encTapeKey encNand := by
  have f := fst encCNF encUnary
  have s := unary_mul' (P.compact V).slots (P.links V).cost
  exact NandCode.first_time (port := E.route) E.machine (s.comp f)
    ((copies_time V).comp f) ((P.bitsNeeded_poly V.dim).comp f) (V.dim.comp f) E.route_time

theorem check_spec (φ : CNF ℕ) (i : ℕ) (hi : i < ((P.links V).test φ).tapes) :
    NandCode.FirstCopy (E.check φ i) (P.bitsNeeded m φ) (copies m φ) (m φ)
      ((P.links V).test φ) (V.accept φ) i :=
  ((E.spec φ i hi).spread ((P.links V).positive φ) ((P.links V).turn φ)).first
    (Nat.succ_pos _) (Nat.succ_pos _) (P.compact_short V φ i)

theorem check_size (φ : CNF ℕ) (i : ℕ) (hi : i < ((P.links V).test φ).tapes) :
    NandCode.wires (E.check φ i) + 2 + 7 * (((P.links V).test φ).slots * copies m φ *
      min (P.bitsNeeded m φ) (m φ)) ≤ (P.logN φ)^compilerPower a := by
  obtain ⟨hs,hw⟩ := P.port_bounds V φ (E.width φ) (E.slots φ)
  have he := Nat.pow_le_pow_right (n := P.logN φ) (by have := P.logN_large φ; omega)
    (evaluator_le a)
  have h := NandCode.first_cost _ _ _ _ _ _ (P.logN_large φ) hs ((E.width φ).trans he) hw
    ((E.size φ i hi).trans he)
  unfold check copies
  rw [NandCode.first_size]
  refine le_trans ?_ h
  unfold NandCode.offset
  omega

noncomputable def first : FirstCircuit P V (copies m) m where
  code := E.check
  machine := E.check_time
  copies := copies_time V
  spec := E.check_spec
  size := E.check_size

end ViewProgram
end General.Compressed
