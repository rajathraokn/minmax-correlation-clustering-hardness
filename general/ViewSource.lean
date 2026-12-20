import ViewGap
import ViewTime
import ViewReject
import LocalVerifier

/-! A uniform robust verifier with succinct local views suffices for
the single-copy projection game. -/
namespace General.Compressed.LocalVerifier

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded
  Turing.MultiTapeTM ComputableInPolyTime

variable {A C : ℕ} (V : LocalVerifier A C)

def output (φ : CNF ℕ) : Instance (bitBudget A C φ) :=
  if (V.test φ).available (V.accept φ)
  then ((V.test φ).totalize (V.accept φ)).game
  else rejectGame (bitBudget A C φ)

theorem output_yes (φ : CNF ℕ) (h : φ ∈ ThreeSAT) :
    ((V.output φ).toGraph projectionEval).Satisfiable := by
  obtain ⟨av,perfect⟩ := (V.test φ).totalize_yes (V.accept φ) (V.yes φ h)
  have e : V.output φ = ((V.test φ).totalize (V.accept φ)).game := ite_eq_left av
  exact (congrArg (fun G : Instance (bitBudget A C φ) => (G.toGraph projectionEval).Satisfiable)
    e).mpr (ViewTest.complete _ perfect)

theorem output_no (ha : 0 < A) (hc : 0 < C) (φ : CNF ℕ) (h : φ ∉ ThreeSAT) :
    1 - ((V.output φ).toGraph projectionEval).unsatVal ≤ 1 / (denominator A C φ : ℝ) := by
  let value := fun G : Instance (bitBudget A C φ) => 1 - (G.toGraph projectionEval).unsatVal
  change value (V.output φ) ≤ _
  unfold output
  split
  · rename_i av
    exact ViewTest.sound _ (V.positive φ).1 (V.positive φ).2
      ((V.test φ).totalize_no (V.accept φ) av (V.no φ h))
  · have g : 2 ≤ denominator A C φ := (source_scale_large (paddedSize_large A C φ)).1
    have le : denominator A C φ ≤ bitBudget A C φ :=
      (Nat.le_self_pow hc.ne' _).trans (Nat.le_mul_of_pos_left _ ha)
    apply (rejectGame_sound _).trans
    apply one_div_le_one_div_of_le (Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) g))
    exact_mod_cast le.trans (Nat.lt_two_pow_self (n := bitBudget A C φ)).le

theorem output_poly :
    ComputableInPolyTime (fun φ => (V.output φ).edges.map arcData) encCNF (encList encArcData) := by
  have labels := ViewTest.labels_poly A C
  have av := ViewTest.available_poly (U := V.test) (P := V.accept) V.tapes labels V.check
  have t := ViewTest.tables_poly (A := A) (C := C)
    (fun φ => (V.test φ).totalize (V.accept φ))
    (fun z => (V.test z.1).query z.2.1 z.2.2) V.repaired V.tapes V.slots V.query
    (V.repaired_poly labels) (fun _ _ _ => rfl) V.repaired_eq
  have time := ComputableInPolyTime.ite av t (rejectGame_poly (bitBudget A C) labels)
  have eq (φ : CNF ℕ) : (V.output φ).edges.map arcData =
      if (V.test φ).available (V.accept φ)
      then ((V.test φ).totalize (V.accept φ)).game.edges.map arcData
      else (rejectGame (bitBudget A C φ)).edges.map arcData := by
    unfold output
    split <;> rfl
  simp_rw [eq]
  exact time

def singleCopy (ha : 0 < A) (hc : 0 < C) : SingleCopy A C where
  game := V.output
  time := V.output_poly
  yes := V.output_yes
  no := V.output_no ha hc

end General.Compressed.LocalVerifier
