import PlaneSound
import NandSentinelTime
import ScalarProgram

/-! A scan through at most q⁴ addressed blocks suffices. The transition
may use state q as an absorbing failure state. No regularity is assumed
of the raw q bits returned for any block. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure AcceptanceScan (k A C : ℕ) where
  steps : TapeKey → ℕ
  init : TapeKey → ℕ
  base : TapeKey → ℕ → ℕ
  T : TapeKey → ℕ → ℕ → ℕ → ℕ
  count : ComputableInPolyTime steps encTapeKey encUnary
  start : ComputableInPolyTime init encTapeKey encUnary
  addr : ComputableInPolyTime (fun z : TapeKey × ℕ => base z.1 z.2)
    (encProd encTapeKey encUnary) encUnary
  next : ComputableInPolyTime (fun z : (TapeKey × ℕ) × Pos => T z.1.1 z.1.2 z.2.1 z.2.2)
    (encProd (encProd encTapeKey encUnary) encPos) encUnary
  valid : ∀ φ, ∀ i < (outerTable k A C φ).test.tapes,
    let q := modulus k A C φ
    let x := (φ,i)
    steps x ≤ q^4 ∧ init x ≤ q ∧ (∀ j < steps x, base x j + q ≤ width q) ∧
      (∀ j < steps x, ∀ a ≤ q, ∀ b < q, T x j a b ≤ q) ∧
      ∀ bits : Cube (width q),
        NandCode.travel (List.ofFn bits) q (init x) (base x) (T x) (steps x) = 0 ↔
          (outerTable k A C φ).check i (List.ofFn bits) = true

theorem scan_cost {q r : ℕ} (h : 2 ≤ q) (hr : r ≤ q^4) :
    NandCode.cursor (width q+1) (q+1) r ≤ q^14 := by
  have pos : 0 < q := by omega
  have b : NandCode.columnCost (q+1) ≤ 12*q^2 := by
    unfold NandCode.columnCost
    nlinarith
  have a : NandCode.columnCost (q+1)*(q+1)*r ≤ 24*q^7 := calc
    _ ≤ 12*q^2*(2*q)*q^4 := Nat.mul_le_mul (Nat.mul_le_mul b (by omega)) hr
    _ = _ := by ring
  have u : q^3 ≤ q^7 := Nat.pow_le_pow_right pos (by decide)
  have v : q ≤ q^7 := Nat.le_self_pow (by decide) _
  have g : 128*q^7 ≤ q^14 := by
    rw [show (14 : ℕ) = 7+7 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 7)
  rw [NandCode.cursor,width,← pow_two,← pow_succ,show (2:ℕ)+1 = 3 from rfl]
  omega

variable {k A C : ℕ} (S : AcceptanceScan k A C)

def AcceptanceScan.code (z : TapeKey) : NandCode :=
  let q := modulus k A C z.1
  NandCode.sentinel (width q) q (S.init z) (S.base z) (S.T z) (S.steps z)

theorem AcceptanceScan.machine : ComputableInPolyTime S.code encTapeKey encNand := by
  have q := (scalarPrime_time k A C).comp (fst encCNF encUnary)
  exact NandCode.sentinel_time (width_time q) q S.start (base := S.base) (T := S.T)
    S.addr S.next S.count

def AcceptanceScan.program : AcceptProgram k ((19+k)*14) A C where
  code := S.code
  machine := S.machine
  valid φ i hi := by
    have pos : 0 < modulus k A C φ := (primeFact k (paddedSize A C φ)).out.pos
    exact NandCode.sentinel_wf (by unfold width; positivity) (S.valid φ i hi).2.2.1
  inputs _ _ _ := rfl
  accept φ i hi x := by
    obtain ⟨_,init,hb,ht,ok⟩ := S.valid φ i hi
    have pos : 0 < modulus k A C φ := (primeFact k (paddedSize A C φ)).out.pos
    exact Bool.eq_iff_iff.mpr ((NandCode.sentinel_output pos hb init ht x).trans (ok x))
  size φ i hi := by
    have big : 2 ≤ modulus k A C φ := (primeFact k (paddedSize A C φ)).out.two_le
    rw [AcceptanceScan.code,NandCode.sentinel_size,pow_mul]
    exact (scan_cost big (S.valid φ i hi).1).trans
      (Nat.pow_le_pow_left (scalar_bounds k (padded_four A C φ)).2.2 14)

noncomputable def verifiedScan {d b : ℕ}
    (P : OnePassPlan (compilerPower (answerPower 261 3920)) d b)
    (S : AcceptanceScan 261 P.A P.C) :
    ViewProgram P (verifiedOuter P.A P.C) :=
  verifiedProgram (e := 3920) P S.program

theorem scan_exponent :
    compilerPower (answerPower 261 3920) = 114324 + 9*degreeExponent := by
  unfold compilerPower evaluatorPower answerPower localPower
  ring

end General.Compressed.ClauseField
