import ScanResidual

/-! A degree check at one target uses exactly q+1 arithmetic positions.
After interpolation, subtract the value at the target. -/
namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

open Finset
variable {q : ℕ} [NeZero q]

def degreeOp (q n x j a y : ℕ) :=
  if decide (j = q) then Residues.sub q a y
  else if decide (j+1 ≤ n) then a + Residues.mul q y (Residues.basis q n j x)
  else a

theorem degree_run (n x : ℕ) (u Y : ℕ → ℕ) (room : n ≤ q)
    (samples : ∀ j < n, Y j = u j) (target : Y q = u x) :
    run q 0 (fun j a => degreeOp q n x j a (Y j)) (q+1) = 0 ↔
      Residues.interp q n u x % q = u x % q := by
  let op := fun j a => degreeOp q n x j a (Y j)
  have terms (k) (hk : k ≤ n) :
      (run q 0 op k : ZMod q) =
      ∑ j ∈ range k, (Residues.mul q (u j) (Residues.basis q n j x) : ZMod q) := by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      have e (a) : op k a = a + Residues.mul q (u k) (Residues.basis q n k x) := by
        simp [op,degreeOp,show k ≠ q by omega,show k < n by omega,samples k (by omega)]
      rw [run,e,Residues.cast_mod,Nat.cast_add,ih (by omega),sum_range_succ]
  have pre : run q 0 op q = run q 0 op n := idle _ _ room (by
    intro j ge lt a
    simp [op,degreeOp,lt.ne,not_lt.mpr ge])
  have last (a) : op q a = Residues.sub q a (u x) := by simp [op,degreeOp,target]
  change run q 0 op _ = 0 ↔ _
  rw [zero_iff,run,last,pre,Residues.cast_mod,Residues.cast_sub,terms _ le_rfl,
    sub_eq_zero,Residues.equal,Residues.interp,Residues.cast_total]

omit [NeZero q] in
theorem sample_eq (w : Point) {i j : ℕ} (hi : i < q) (hj : j < q) :
    sample q w (i,j) = value q i j w := by
  simp only [sample,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj]

end General.Compressed.ClauseField.Scan
