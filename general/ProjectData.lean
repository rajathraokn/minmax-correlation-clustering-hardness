import ProjectYes
import OnePass

/-! Projection hypotheses for the one-pass source. The chosen list may depend
on the entire left labeling, and may initially have no elements. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

variable {K d b : ℕ} {P : OnePassPlan K d b} (S : DecoderData P)

def DecoderData.ofProjection
    (yes : ∀ φ, φ ∈ ThreeSAT → ((P.links S.V).install S.I φ).ProjectYes
      ((P.links S.V).test φ) (S.V.accept φ) (S.I φ).width)
    (no : ∀ φ, φ ∉ ThreeSAT → ((P.links S.V).install S.I φ).ProjectSound
      ((P.links S.V).test φ) (S.V.accept φ) (S.L φ) (1 / (Nat.log 2 (P.size φ) : ℝ)))
    (pad : ∀ φ, φ ∉ ThreeSAT → S.L φ = 0 ∨
      ∀ i < ((P.links S.V).test φ).tapes, ∃ y : Cube (S.m φ),
        S.V.accept φ i (List.ofFn y) = true) : Ingredients P where
  toDecoderData := S
  enc φ h := Decoder.encodesShort_of_project _ _ (S.pos φ).2 (yes φ h)
  list φ h := Decoder.rows_of_project _ _ (no φ h) (pad φ h)

end General.Compressed
