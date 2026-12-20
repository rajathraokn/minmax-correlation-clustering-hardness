import Ingredients
import BlockGuard

/-! One pass: compose the compacted outer test with the guarded inner decoder. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

noncomputable def Ingredients.verifier {K d b : ℕ} {P : OnePassPlan K d b}
    (S : Ingredients P) : LocalVerifier P.A P.C :=
  let V := P.compact S.V
  let G : ∀ φ, Inner (S.m φ) (bitBudget P.A P.C φ) := fun φ => (S.I φ).guard
  have install : ∀ φ, (V.wiring P.A P.C P.D).install G φ =
      ((P.links S.V).install S.I φ).restrict (S.I φ).symbol (S.I φ).width := fun _ => rfl
  V.finishList G P.base P.degree (L := S.L)
    (fun φ => P.compact_error φ (S.error φ))
    (fun φ => P.list_fit φ (S.length φ))
    S.machine.guard S.pos
    (fun φ => ⟨(S.symbol φ).symm ▸ P.symbol_fit φ (S.m φ) (S.width φ),
      P.block_fit φ (S.block φ)⟩)
    (fun φ z r x a h => by
      obtain ⟨hx, ha, -⟩ := (Inner.guard_decode (S.I φ) z r x a).mp h
      exact ⟨ha, hx⟩)
    (fun φ h => by
      rw [install φ]
      exact Decoder.restrict_encodes _ _ _ _
        (fun i j y => (S.symbol φ).symm ▸ P.compact_short S.V φ i j y) (S.enc φ h))
    (fun φ h => by
      rw [install φ]
      exact Decoder.rows_mono _ _
        (Decoder.restrict_rows _ _ _ _ (S.list φ h))
        (decoder_error (A := P.A) (C := P.C) (a := 2) le_rfl φ))

noncomputable def Ingredients.singleCopy {K d b : ℕ} {P : OnePassPlan K d b}
    (S : Ingredients P) : SingleCopy P.A P.C :=
  S.verifier.singleCopy
    (lt_of_lt_of_le (pow_pos (by norm_num) _) P.base)
    (lt_of_lt_of_le (by norm_num) P.width)

theorem one_pass_source (K d b : ℕ) (build : ∀ P : OnePassPlan K d b, Nonempty (Ingredients P)) :
    ∃ A C, Nonempty (SingleCopy A C) := by
  obtain ⟨P⟩ := OnePassPlan.exists_plan K d b
  obtain ⟨S⟩ := build P
  exact ⟨P.A, P.C, ⟨S.singleCopy⟩⟩

end General.Compressed

