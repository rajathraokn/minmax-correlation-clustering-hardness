import OnePassPlan

/-! Framed unary encodings. Each appended NAND references wire zero.
Padding to M wires preserves both the input count and the output index. -/
namespace General.Compressed
open Turing.MultiTapeTM ComputableInPolyTime

abbrev NandCode := ℕ × ℕ × List Pos
abbrev encNand := encProd encUnary (encProd encUnary (encList encPos))

namespace NandCode

def wires (c : NandCode) := c.1 + c.2.2.length

def pad (M : ℕ) (c : NandCode) : NandCode :=
  (c.1, c.2.1, c.2.2 ++ List.replicate (M - wires c) (0,0))

theorem wires_pad {M : ℕ} {c : NandCode} (h : wires c ≤ M) :
    wires (pad M c) = M := by
  simp only [wires, pad, List.length_append, List.length_replicate] at *
  omega

variable {X : Type} {ι : X ↪ List Bool}

theorem pad_poly {M : X → ℕ} {c : X → NandCode}
    (size : ComputableInPolyTime M ι encUnary) (build : ComputableInPolyTime c ι encNand) :
    ComputableInPolyTime (fun x => pad (M x) (c x)) ι encNand := by
  have count := unary_add' build.fst' (length_list' build.snd'.snd')
  have extra := unary_sub.comp (size.prod count)
  have zero : ComputableInPolyTime (fun _ : X => (0,0)) ι encPos := const _
  have tail := ComputableInPolyTime.replicate extra zero
  exact build.fst'.prod (build.snd'.fst'.prod ((listAppend encPos).comp
    (build.snd'.snd'.prod tail)))

end NandCode
end General.Compressed
