import RepeatCheck

namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace NandCode
variable {X : Type} {ι : X ↪ List Bool}

theorem repeat_time {c : X → NandCode} {w R m slots : X → ℕ}
    (hc : ComputableInPolyTime c ι encNand)
    (hw : ComputableInPolyTime w ι encUnary) (hr : ComputableInPolyTime R ι encUnary)
    (hm : ComputableInPolyTime m ι encUnary) (hs : ComputableInPolyTime slots ι encUnary) :
    ComputableInPolyTime (fun x => repeatCheck (c x) (w x) (R x) (m x) (slots x))
      ι encNand := by
  have n := unary_min.comp (hw.prod hm)
  have f := fst ι encUnary
  have i := snd ι encUnary
  have d := unary_div' i (n.comp f)
  have b := unary_mod' i (n.comp f)
  have q := hr.comp f
  have p := hw.comp f
  exact enforce_poly (ps := fun x => pairAt (w x) (R x) (m x)) hc
    ((unary_add' (unary_mul' d p) b).prod
      (unary_add' (unary_mul' (unary_mul' (unary_div' d q) q) p) b))
    (unary_mul' (unary_mul' hs hr) n)

end NandCode

variable {K d b : ℕ} (P : OnePassPlan K d b) {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ}
    (V : OuterTest m δ) (R k : CNF ℕ → ℕ)

/-- A predicate on a local word with space for repeated symbols and a
witness. The size bound counts the equality checks and the accumulator. -/
structure FirstCircuit where
  code : CNF ℕ → ℕ → NandCode
  machine : ComputableInPolyTime (fun z : CNF ℕ × ℕ => code z.1 z.2)
    (encProd encCNF encUnary) encNand
  copies : ComputableInPolyTime R encCNF encUnary
  spec : ∀ φ, ∀ i < ((P.links V).test φ).tapes, NandCode.FirstCopy (code φ i)
    (P.bitsNeeded m φ) (R φ) (k φ) ((P.links V).test φ) (V.accept φ) i
  size : ∀ φ, ∀ i < ((P.links V).test φ).tapes,
    NandCode.wires (code φ i) + 2 + 7 * (((P.links V).test φ).slots * R φ *
      min (P.bitsNeeded m φ) (m φ)) ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K

namespace FirstCircuit
variable {P V R k} (F : FirstCircuit P V R k)

noncomputable def build (φ : CNF ℕ) (i : ℕ) :=
  NandCode.pad (P.size φ) (NandCode.repeatCheck (F.code φ i) (P.bitsNeeded m φ)
    (R φ) (m φ) ((P.links V).test φ).slots)

theorem build_time : ComputableInPolyTime (fun z : CNF ℕ × ℕ => F.build z.1 z.2)
    (encProd encCNF encUnary) encNand := by
  have φ := fst encCNF encUnary
  have slots := unary_mul' (P.compact V).slots (P.links V).cost
  exact NandCode.pad_poly (P.size_poly.comp φ) (NandCode.repeat_time F.machine
    ((P.bitsNeeded_poly V.dim).comp φ) (F.copies.comp φ) (V.dim.comp φ) (slots.comp φ))

theorem build_spec (φ : CNF ℕ) (i : ℕ) (hi : i < ((P.links V).test φ).tapes) :
    NandCode.wires (F.build φ i) = P.size φ ∧
    NandCode.Witness (F.build φ i) (P.bitsNeeded m φ) (R φ) (k φ)
      ((P.links V).test φ) (V.accept φ) i := by
  refine ⟨NandCode.wires_pad ?_, (F.spec φ i hi).certify.pad _⟩
  rw [NandCode.repeat_size]
  exact (F.size φ i hi).trans (P.cover φ)

end FirstCircuit
end General.Compressed
