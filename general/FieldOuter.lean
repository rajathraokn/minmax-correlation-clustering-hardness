import OuterTest
import FieldBits
import FieldTime
import Alphabet

/-! Alphabet compression of a uniform outer test. Each slot is expanded into one
coordinate per element of a prime field, and the residue is written directly in
binary in the low bits of the cube. The machines never enumerate the cube. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-- The word-level machine output agrees with `fieldBits` on every encoded point,
in both the binary branch and the identity branch. -/
theorem fieldWord_ofFn {m : ℕ} (p t : ℕ) (x : Cube m) :
    fieldWord m p t (List.ofFn x) = List.ofFn (fieldBits p x t) := by
  by_cases h : Nat.log 2 p + 1 ≤ m
  · simp only [fieldWord, fieldBits, fingerprint, h, ↓reduceIte]
  · simp only [fieldWord, fieldBits, h, ↓reduceIte]

namespace OuterTest

variable {m r : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ}

/-- Read the original answer at slot `u / p` and write its residue at `u % p` in binary. -/
def fieldRead (V : OuterTest m δ) (r : CNF ℕ → ℕ) (z : AnswerInput) : Point :=
  fieldWord (m z.1) (fieldSize (m z.1) (r z.1)) (z.2.2.1 % fieldSize (m z.1) (r z.1))
    (V.read (z.1, z.2.1, z.2.2.1 / fieldSize (m z.1) (r z.1), z.2.2.2))

theorem fieldRead_poly (V : OuterTest m δ) (hr : ComputableInPolyTime r encCNF encUnary) :
    ComputableInPolyTime (V.fieldRead r) encAnswerInput encPoint := by
  have z : ComputableInPolyTime (fun x => x) encAnswerInput encAnswerInput := id'
  have p := (fieldSize_poly V.dim hr).comp z.fst'
  have u := z.snd'.snd'.fst'
  have y := V.decode.comp (z.fst'.prod (z.snd'.fst'.prod
    ((unary_div' u p).prod z.snd'.snd'.snd')))
  exact fieldWord_poly (V.dim.comp z.fst') p (fun x => (fieldSize_bounds _ _).1.pos)
    (unary_mod' u p) y

/-- Compress the alphabet of an outer test with additive loss `1/(r+1)`. -/
def compress (V : OuterTest m δ) (hr : ComputableInPolyTime r encCNF encUnary) :
    OuterTest m (fun φ => δ φ + 1 / ((r φ : ℝ)+1)) where
  test φ := (V.test φ).expand (fieldSize (m φ) (r φ)) (fieldBits (fieldSize (m φ) (r φ)))
  accept := V.accept
  read := V.fieldRead r
  dim := V.dim
  tapes := V.tapes
  slots := unary_mul' V.slots (fieldSize_poly V.dim hr)
  positive φ := ⟨(V.positive φ).1,
    Nat.mul_pos (V.positive φ).2 (fieldSize_bounds _ _).1.pos⟩
  query := by
    let E := encProd encCNF encPos
    have z : ComputableInPolyTime (fun x => x) E E := id'
    have p := (fieldSize_poly V.dim hr).comp z.fst'
    have u := z.snd'.snd'
    exact unary_pair.comp ((V.query.comp (z.fst'.prod (z.snd'.fst'.prod
      (unary_div' u p)))).prod (unary_mod' u p))
  check := V.check
  decode := V.fieldRead_poly hr
  spec φ i j x := by
    simp only [fieldRead, V.spec, ViewTest.expand]
    exact fieldWord_ofFn _ _ _
  yes φ h := ViewTest.expand_yes _ _ (fieldSize_bounds _ _).1.pos _ _ (V.yes φ h)
  no φ h := ViewTest.expand_no _ (fieldSize_bounds _ _).1.pos (by positivity)
    (fieldBits_separated (m φ) (r φ)) (V.no φ h)

theorem compress_short (V : OuterTest m δ) (hr : ComputableInPolyTime r encCNF encUnary)
    (φ : CNF ℕ) (i j : ℕ) (x : Cube (m φ)) :
    Short (Nat.log 2 (fieldSize (m φ) (r φ)) + 1) (((V.compress hr).test φ).answer i j x) :=
  fieldBits_short (fieldSize_bounds _ _).1.pos _ _

theorem compress_alphabet (V : OuterTest m δ) (hr : ComputableInPolyTime r encCNF encUnary)
    (φ : CNF ℕ) :
    ∃ S : Finset (Cube (m φ)), S.card ≤ 2*((m φ+1)*(r φ+1)^2) ∧
      ∀ i j x, ((V.compress hr).test φ).answer i j x ∈ S := by
  obtain ⟨S, le, mem⟩ := fieldBits_alphabet (m φ) (r φ)
  exact ⟨S, le, fun i j x => mem _ _⟩

theorem compress_slots (V : OuterTest m δ) (hr : ComputableInPolyTime r encCNF encUnary)
    (φ : CNF ℕ) :
    ((V.compress hr).test φ).slots ≤ (V.test φ).slots * (2*((m φ+1)*(r φ+1)^2)) :=
  Nat.mul_le_mul_left _ (fieldSize_bounds _ _).2.2

end OuterTest
end General.Compressed

