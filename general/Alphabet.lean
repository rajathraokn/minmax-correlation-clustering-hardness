import AlphabetBound
import AlphabetRun
import ViewSource

/-! A uniform alphabet reduction for robust verifiers. Coordinates of
the new answer come from a common small set of padded symbols. Only
the number of slots grows. The random tape and view code stay unchanged. -/
namespace General.Compressed.LocalVerifier

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {A C : ℕ} {δ : CNF ℕ → ℝ} (V : LocalVerifier A C δ)
    {r : CNF ℕ → ℕ} (rate : ComputableInPolyTime r encCNF encUnary)

def modulus (A C : ℕ) (r : CNF ℕ → ℕ) (φ : CNF ℕ) :=
  fieldSize (bitBudget A C φ) (r φ)

theorem modulus_pos (A C : ℕ) (r : CNF ℕ → ℕ) (φ : CNF ℕ) :
    0 < modulus A C r φ := (fieldSize_bounds _ _).1.pos

theorem modulus_poly (A C : ℕ) (hr : ComputableInPolyTime r encCNF encUnary) :
    ComputableInPolyTime (modulus A C r) encCNF encUnary :=
  fieldSize_poly (bitBudget_poly A C) hr

/-- Each slot is expanded into a coordinate for every element of the
chosen prime field. The additive loss is at most 1/(r+1). -/
def reduceAlphabet (hr : ComputableInPolyTime r encCNF encUnary) :
    LocalVerifier A C (fun φ => δ φ + 1 / ((r φ : ℝ)+1)) where
  test := V.coded (modulus A C r)
  accept := V.accept
  read := V.readCode (modulus A C r)
  tapes := V.tapes
  slots := unary_mul' V.slots (modulus_poly A C hr)
  positive φ := ⟨(V.positive φ).1,Nat.mul_pos (V.positive φ).2 (modulus_pos A C r φ)⟩
  query := V.coded_query _ (modulus_poly A C hr)
  check := V.check
  decode := V.readCode_poly _ (modulus_poly A C hr) (modulus_pos A C r)
  spec := V.readCode_eq _
  yes φ h := ViewTest.expand_yes _ _ (modulus_pos A C r φ) _ _ (V.yes φ h)
  no φ h := ViewTest.expand_no _ (modulus_pos A C r φ) (by positivity)
    (shorten_separated (bitBudget A C φ) (r φ)) (V.no φ h)

theorem reduced_alphabet (φ : CNF ℕ) :
    ∃ S : Finset (Cube (bitBudget A C φ)), S.card ≤ 2*((bitBudget A C φ+1)*(r φ+1)^2) ∧
      ∀ i j x, ((V.reduceAlphabet rate).test φ).answer i j x ∈ S := by
  obtain ⟨S,le,mem⟩ := shorten_alphabet (bitBudget A C φ) (r φ)
  exact ⟨S,le,fun i j x => mem _ _⟩

theorem reduced_slots (φ : CNF ℕ) :
    ((V.reduceAlphabet rate).test φ).slots ≤
      (V.test φ).slots * (2*((bitBudget A C φ+1)*(r φ+1)^2)) :=
  Nat.mul_le_mul_left _ (fieldSize_bounds _ _).2.2

/-- Reserve half the desired soundness for alphabet reduction. -/
def finishAlphabet (slack : ∀ φ, δ φ ≤ 1 / (2 * (denominator A C φ : ℝ))) :
    LocalVerifier A C := by
  let R := V.reduceAlphabet (unary_mul' (const 2) (denominator_poly A C))
  refine { R with no := ?_ }
  intro φ h p v hv
  refine (R.no φ h p v hv).trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have g : 0 < (denominator A C φ : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2)
      (source_scale_large (paddedSize_large A C φ)).1)
  push_cast
  have inv := one_div_le_one_div_of_le (by positivity : 0 < 2*(denominator A C φ : ℝ))
    (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1))
  apply (add_le_add (slack φ) inv).trans
  exact le_of_eq (by field_simp; ring)

end General.Compressed.LocalVerifier
