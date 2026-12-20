import NandPad
import ProjectData

/-! The local predicate must recognize the words actually obtainable from
accepting outer views, in the order of the regularized slots. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace NandCode
variable {m : ℕ}

def symbol {c : NandCode} (w : ℕ) (x : Solution c) (j : ℕ) : Cube m :=
  shortSlice m (j*w) w (List.ofFn x.val)

structure Recognizes (c : NandCode) (w : ℕ) (T : ViewTest m)
    (ok : ℕ → Point → Bool) (i : ℕ) : Prop where
  valid : WF c
  inputs : c.1 = T.slots * w
  forward : ∀ y : Decoder.ValidView m ok i, ∃ x : Solution c, ∀ j < T.slots,
    symbol w x j = T.answer i j y.val
  backward : ∀ x : Solution c, ∃ y : Decoder.ValidView m ok i, ∀ j < T.slots,
    symbol w x j = T.answer i j y.val

theorem Recognizes.pad {c : NandCode} {w i : ℕ} {T : ViewTest m} {ok : ℕ → Point → Bool}
    (h : Recognizes c w T ok i) (M : ℕ) : Recognizes (NandCode.pad M c) w T ok i where
  valid := wf_pad M h.valid
  inputs := h.inputs
  forward y := by
    obtain ⟨x,hx⟩ := h.forward y
    exact ⟨padEquiv M h.valid x,hx⟩
  backward x := h.backward ((padEquiv M h.valid).symm x)

end NandCode

variable {K d b : ℕ} {P : OnePassPlan K d b} (S : DecoderData P)

/-- Supplying just the outer view bit count cannot justify padding.
Charge every input bit and every internal NAND gate. -/
structure LocalCircuit where
  code : CNF ℕ → ℕ → NandCode
  machine : ComputableInPolyTime (fun z : CNF ℕ × ℕ => code z.1 z.2)
    (encProd encCNF encUnary) encNand
  size : ∀ φ, ∀ i < ((P.links S.V).test φ).tapes,
    NandCode.wires (code φ i) ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K
  spec : ∀ φ, ∀ i < ((P.links S.V).test φ).tapes,
    NandCode.Recognizes (code φ i) (P.bitsNeeded S.m φ)
      ((P.links S.V).test φ) (S.V.accept φ) i

namespace LocalCircuit
variable {S} (F : LocalCircuit S)

def padded (φ : CNF ℕ) (i : ℕ) := NandCode.pad (P.size φ) (F.code φ i)

theorem padded_poly : ComputableInPolyTime (fun z : CNF ℕ × ℕ => F.padded z.1 z.2)
    (encProd encCNF encUnary) encNand :=
  NandCode.pad_poly (P.size_poly.comp (ComputableInPolyTime.fst encCNF encUnary)) F.machine

theorem padded_spec (φ : CNF ℕ) (i : ℕ) (hi : i < ((P.links S.V).test φ).tapes) :
    NandCode.wires (F.padded φ i) = P.size φ ∧
    NandCode.Recognizes (F.padded φ i) (P.bitsNeeded S.m φ)
      ((P.links S.V).test φ) (S.V.accept φ) i :=
  ⟨NandCode.wires_pad ((F.size φ i hi).trans (P.cover φ)), (F.spec φ i hi).pad _⟩

end LocalCircuit
end General.Compressed
