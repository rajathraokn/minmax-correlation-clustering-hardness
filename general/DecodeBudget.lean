import ScanProgram
import DecodeRate
import DecodeSize

/-! Fix all exponents before choosing the padding plan. For M = 2^t
the inner grid parameter is M², so its logarithm is exactly 2t. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL

variable {d b : ℕ} (P : OnePassPlan scalarPower d b) (φ : CNF ℕ)

theorem inner_log : side (P.size φ ^ 2) = Nat.log 2 (P.size φ) * 2 := by
  unfold side OnePassPlan.size decoderSize
  rw [← pow_mul,Nat.log_pow (by decide),Nat.log_pow (by decide)]

theorem inner_large : 3 ≤ Nat.log 2 (P.size φ) := by
  rw [P.log_size]
  have := Nat.pow_le_pow_left (stageRate_large P.A P.C 0 φ) 2
  omega

theorem inner_grid (i : ℕ) (hi : i < ((P.links (verifiedOuter P.A P.C)).test φ).tapes) :
    Layout (NandCode.formula ((verifiedFirst P).build φ i)) (side (P.size φ ^ 2))
      (dim (P.size φ ^ 2)) := by
  have large : 8 ≤ P.size φ :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (inner_large P φ)).trans
      (Nat.pow_log_le_self _ (by unfold OnePassPlan.size decoderSize; positivity))
  exact NandCode.formula_layout _ large ((verifiedFirst P).build_spec φ i hi).1.le

theorem inner_symbol :
    P.bitsNeeded (scalarWidth P.A P.C) φ ≤ side (P.size φ ^ 2) := by
  have hr := P.logN_large φ
  have hf := field_cost hr ((verifiedView P).width φ) (P.twice_list φ)
  have he : answerPower 261 3920 + 6 ≤ scalarPower := by
    unfold scalarPower compilerPower evaluatorPower
    omega
  have hm := hf.trans ((Nat.pow_le_pow_right (by omega) he).trans (P.cover φ))
  have h := Nat.log_mono_right (b := 2) hm
  rw [inner_log]
  exact (Nat.succ_le_succ h).trans (show Nat.log 2 (P.size φ) + 1 ≤ _ by
    have := inner_large P φ
    omega)

set_option exponentiation.threshold 1700 in
theorem inner_budget :
    let N := P.size φ ^ 2
    let t := Nat.log 2 (P.size φ)
    (side N)^257 ≤ t^514 ∧ width (scalarPrime 261 N) ≤ t^1680 := by
  intro N t
  have ht : 3 ≤ t := inner_large P φ
  have h : 4 ≤ N := by
    have : 8 ≤ P.size φ := (Nat.pow_le_pow_right (by decide : 0 < 2) (inner_large P φ)).trans
      (Nat.pow_log_le_self _ (by unfold OnePassPlan.size decoderSize; positivity))
    unfold N
    nlinarith
  have hl : side N ≤ t^2 := by
    rw [inner_log]
    change t*2 ≤ t^2
    nlinarith
  constructor
  · exact (Nat.pow_le_pow_left hl 257).trans_eq (pow_mul t 2 257).symm
  · have hq : scalarPrime 261 N ≤ t^560 :=
      (scalar_bounds 261 h).2.2.trans ((Nat.pow_le_pow_left hl 280).trans_eq (pow_mul t 2 280).symm)
    exact (Nat.mul_le_mul (Nat.mul_le_mul hq hq) hq).trans_eq (by rw [← pow_add,← pow_add])

end General.Compressed.ClauseField
