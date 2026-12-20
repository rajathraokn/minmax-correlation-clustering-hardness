import ScanPhase

namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {q : ℕ} (cell : ℕ → ℕ → Pos) (ops : ℕ → ℕ → ℕ → ℕ → ℕ) (bits : Point)

theorem one_phase (hq : 0 < q) (start r seed : ℕ) (P : Prop) [Decidable P]
    (init : stream cell ops bits start q ((q+2)*r) = if P then seed%q else q) :
    stream cell ops bits start q ((q+2)*(r+1)) =
      if P ∧ run q seed (arithmetic q bits cell ops r) (q+1) = 0 then 0 else q := by
  let op := arithmetic q bits cell ops r
  have inv (j : ℕ) (hj : j ≤ q+1) :
      stream cell ops bits start q ((q+2)*r+j) = if P then run q seed op j else q := by
    induction j with
    | zero => exact init
    | succ j ih =>
      rw [← Nat.add_assoc,stream_step cell ops bits start r (by omega : j < q+2)]
      rw [ih (by omega)]
      by_cases good : P
      · rw [ite_eq_left good,ite_eq_left good,ite_eq_right (run_lt hq seed op j).ne,
          ite_eq_right (by omega : j ≠ q+1),run]
      · simp [good]
  rw [Nat.mul_succ,← Nat.add_assoc _ (q+1) 1,
    stream_step cell ops bits start r (by omega : q+1 < q+2)]
  rw [inv _ le_rfl]
  by_cases good : P
  · simp only [good,ite_true,true_and,ite_eq_right (run_lt hq seed op (q+1)).ne,op]
  · simp [good]

def passes (q seed : ℕ) (cell : ℕ → ℕ → Pos) (ops : ℕ → ℕ → ℕ → ℕ → ℕ)
    (bits : Point) (r : ℕ) :=
  run q (if r = 0 then seed else 0) (arithmetic q bits cell ops r) (q+1) = 0

def initial (q seed : ℕ) (ok : Bool) := if ok then seed%q else q

theorem phases (hq : 0 < q) (seed : ℕ) (ok : Bool) (n : ℕ) :
    stream cell ops bits (initial q seed ok) q ((q+2)*(n+1)) = 0 ↔
      ok = true ∧ passes q seed cell ops bits 0 ∧
        ∀ r < n, passes q seed cell ops bits (r+1) := by
  classical
  let A := passes q seed cell ops bits
  let P := fun i => ok = true ∧ A 0 ∧ ∀ r < i, A (r+1)
  have eq (i : ℕ) : stream cell ops bits (initial q seed ok) q ((q+2)*(i+1)) =
      if P i then 0 else q := by
    induction i with
    | zero =>
      have e := one_phase cell ops bits hq (initial q seed ok) 0 seed (ok = true)
        (by rw [Nat.mul_zero]; rfl)
      simpa [P,A,passes] using e
    | succ i ih =>
      have e := one_phase cell ops bits hq (initial q seed ok) (i+1) 0 (P i)
        (by simpa only [Nat.zero_mod] using ih)
      rw [e]
      have pp : P (i+1) ↔ P i ∧ A (i+1) := by
        unfold P
        rw [Nat.forall_lt_succ_right]
        tauto
      simp only [pp,A,passes,Nat.succ_ne_zero,ite_false]
  rw [eq]
  change (if P n then 0 else q) = 0 ↔ P n
  by_cases h : P n <;> simp [h,hq.ne']

end General.Compressed.ClauseField.Scan
