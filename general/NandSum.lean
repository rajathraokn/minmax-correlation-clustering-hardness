import NandScanTime
import ResidueFit

/-! Specialize the state machine to the weighted sums used in
interpolation and the quotient side of the residual equation. -/
namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

def address (q r z : ℕ) := q*(z+q*r)

def addTerm (q : ℕ) (weight : ℕ → ℕ) (j a b : ℕ) :=
  Residues.add q a (Residues.mul q b (weight j))

theorem travel_total (xs : Point) (q : ℕ) (r z w : ℕ → ℕ) (k : ℕ) :
    travel xs q 0 (fun j => address q (r j) (z j)) (addTerm q w) k =
      Residues.total q k (fun j => Residues.mul q (ClauseField.value q (r j) (z j) xs) (w j)) := by
  induction k with
  | zero => simp [travel,Residues.total]
  | succ k ih =>
    rw [travel,ih]
    conv_rhs => rw [Residues.total,List.range_succ,List.map_append,List.foldl_append,
      List.map_singleton,List.foldl_cons,List.foldl_nil]
    rfl

theorem sum_wire (xs : Point) (q k : ℕ) (r z w : ℕ → ℕ) (hq : 0 < q)
    (bounds : ∀ i < k, address q (r i) (z i) + q ≤ xs.length)
    (hn : 0 < xs.length) (i : ℕ) (hi : i < q) :
    wire ((scan xs.length q 0 (fun j => address q (r j) (z j)) (addTerm q w) k).foldl step xs)
        (reg xs.length q k i) = true ↔
      i = Residues.total q k (fun j => Residues.mul q (ClauseField.value q (r j) (z j) xs) (w j)) := by
  rw [← travel_total]
  exact (scan_state xs hn bounds hq (fun _ _ _ _ _ _ => Nat.mod_lt _ hq)).2 i hi

theorem interp_wire (xs : Point) (q k : ℕ) (r z : ℕ → ℕ) (hq : 0 < q)
    (bounds : ∀ i < k, address q (r i) (z i) + q ≤ xs.length)
    (hn : 0 < xs.length) (x i : ℕ) (hi : i < q) :
    wire ((scan xs.length q 0 (fun j => address q (r j) (z j))
        (addTerm q (fun j => Residues.basis q k j x)) k).foldl step xs)
        (reg xs.length q k i) = true ↔
      i = Residues.interp q k (fun j => ClauseField.value q (r j) (z j) xs) x :=
  sum_wire xs q k r z _ hq bounds hn i hi

end General.Compressed.NandCode
