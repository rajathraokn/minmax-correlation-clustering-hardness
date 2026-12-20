import ScanPhase

/-! The first phase uses three multiplicative updates and one
subtraction for each coordinate. All quantities may be noncanonical. -/
namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

open Finset
variable {q : ℕ} [NeZero q]

theorem zero_iff (a : ℕ) (op : ℕ → ℕ → ℕ) (j : ℕ) :
    run q a op j = 0 ↔ (run q a op j : ZMod q) = 0 := by
  have e := Residues.equal (q := q) (run q a op j) 0
  rwa [Nat.mod_eq_of_lt (run_lt (NeZero.pos q) a op j),Nat.zero_mod,Nat.cast_zero] at e

theorem idle (a : ℕ) (op : ℕ → ℕ → ℕ) {n k : ℕ} (le : n ≤ k)
    (skip : ∀ j, n ≤ j → j < k → ∀ u, op j u = u) :
    run q a op k = run q a op n := by
  induction k,le using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [run,skip k h (Nat.lt_succ_self _) _,Nat.mod_eq_of_lt (run_lt (NeZero.pos q) _ _ _)]
    exact ih (fun j hj lt => skip j hj (by omega))

def residualOp (q m : ℕ) (B C D : ℕ → ℕ) (j a y : ℕ) :=
  if decide (j ≤ 2) then a*(B j*y+C j)
  else if decide (j+1 ≤ 3+m) then Residues.sub q a (D (j-3)*y)
  else a

theorem residual_run (A m : ℕ) (B C D Y : ℕ → ℕ) (room : 3+m ≤ q) :
    run q A (fun j a => residualOp q m B C D j a (Y j)) (q+1) = 0 ↔
      lhs q A B C Y % q =
        Residues.total q m (fun j => Residues.mul q (D j) (Y (3+j))) % q := by
  let op := fun j a => residualOp q m B C D j a (Y j)
  have prefixProd (k) (hk : k ≤ 3) :
      (run q A op k : ZMod q) = (A : ZMod q) * ∏ j ∈ range k, ((B j*Y j+C j : ℕ) : ZMod q) := by
    induction k with
    | zero => simp [run]
    | succ k ih =>
      rw [run,Residues.cast_mod,prod_range_succ,← mul_assoc,← ih (by omega)]
      simp only [op,residualOp,show k ≤ 2 by omega,decide_true,ite_true,Nat.cast_mul]
  have sub (k) (hk : k ≤ m) :
      (run q A op (3+k) : ZMod q) = (lhs q A B C Y : ZMod q) -
        ∑ j ∈ range k, (D j : ZMod q)*(Y (3+j) : ZMod q) := by
    induction k with
    | zero =>
      rw [Nat.add_zero,prefixProd _ le_rfl,lhs,Residues.cast_mul,Residues.cast_product]
      simp only [range_zero,sum_empty,sub_zero]
    | succ k ih =>
      have e (a) : op (3+k) a = Residues.sub q a (D k*Y (3+k)) := by
        simp [op,residualOp,show ¬ 3+k ≤ 2 by omega,show k < m by omega]
      rw [← Nat.add_assoc,run,e,Residues.cast_mod,Residues.cast_sub,Nat.cast_mul,
        ih (by omega),sum_range_succ,sub_add_eq_sub_sub]
  rw [idle (n := 3+m) _ op (by omega) (by
    intro j h _ u
    simp [op,residualOp,show ¬ j ≤ 2 by omega,not_lt.mpr h]),
    zero_iff,sub m le_rfl,sub_eq_zero,Residues.equal,Residues.cast_total]
  simp only [Residues.cast_mul]

end General.Compressed.ClauseField.Scan
