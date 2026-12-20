import ScanAll
import ScanDegree

namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure Data where
  q : ℕ
  s : ℕ
  m : ℕ
  d : ℕ
  seed : ℕ
  B : ℕ → ℕ
  C : ℕ → ℕ
  D : ℕ → ℕ

namespace Data
variable (u : Data)

def lineCell (i z : ℕ) : Pos :=
  if decide (i = u.s) then (z,0) else (3+u.m+i,z)

def count (i : ℕ) := (if decide (i = u.s) then u.d*(3+u.m) else u.d)+1

def cell (r j : ℕ) : Pos :=
  if decide (r = 0) then (j,0)
  else u.lineCell ((r-1)/u.q) (if decide (j = u.q) then (r-1)%u.q else j)

def ops (r j a y : ℕ) :=
  if decide (r = 0) then residualOp u.q u.m u.B u.C u.D j a y
  else degreeOp u.q (u.count ((r-1)/u.q)) ((r-1)%u.q) j a y

def phasesN := (u.s+1)*u.q
def length := (u.q+2)*(u.phasesN+1)

structure Fits : Prop where
  room : 3+u.m+u.s ≤ u.q
  row : u.d < u.q
  col : u.d*(3+u.m) < u.q

theorem length_le (h : u.Fits) : u.length ≤ u.q^4 := by
  have room := h.room
  have h₁ : (u.s+1)*u.q+1 ≤ u.q^2 := by
    have := Nat.mul_le_mul_right u.q (show u.s+1+1 ≤ u.q by omega)
    rw [Nat.add_mul _ 1,one_mul] at this
    rw [pow_two]
    omega
  have h₂ : u.q+2 ≤ u.q^2 := by
    have := Nat.mul_le_mul_right u.q (show 2 ≤ u.q by omega)
    rw [pow_two]
    omega
  exact (Nat.mul_le_mul h₂ h₁).trans_eq (by ring)

def lineValue (bits : Point) (i z : ℕ) :=
  let p := u.lineCell i z
  value u.q p.1 p.2 bits

theorem cell_ok (h : u.Fits) (bits : Point) (i : ℕ) (hi : i ≤ u.s) {z : ℕ} (hz : z < u.q) :
    sample u.q bits (u.lineCell i z) = u.lineValue bits i z := by
  have := h.room
  unfold lineValue lineCell
  split
  next => exact sample_eq bits hz (by omega)
  next ne =>
    simp only [decide_eq_true_eq] at ne
    exact sample_eq bits (by omega) hz

theorem count_le (h : u.Fits) (i : ℕ) : u.count i ≤ u.q := by
  unfold count
  split
  · exact h.col
  · exact h.row

theorem data_pass (h : u.Fits) (bits : Point) (r : ℕ) (hr : r < u.phasesN) :
    passes u.q u.seed u.cell u.ops bits (r+1) ↔
      let i := r/u.q
      let x := r%u.q
      Residues.interp u.q (u.count i) (u.lineValue bits i) x % u.q =
        u.lineValue bits i x % u.q := by
  have room := h.room
  have hq : 0 < u.q := by omega
  have : NeZero u.q := ⟨hq.ne'⟩
  have hi : r/u.q ≤ u.s := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr hr)
  let Y := fun j => sample u.q bits (u.cell (r+1) j)
  have read (j) (hj : j < u.q) : Y j = u.lineValue bits (r/u.q) j := by
    simpa [Y,cell,hj.ne] using u.cell_ok h bits _ hi hj
  have last : Y u.q = u.lineValue bits (r/u.q) (r%u.q) := by
    simpa [Y,cell] using u.cell_ok h bits _ hi (Nat.mod_lt r hq)
  have b := degree_run _ _ _ Y (u.count_le h (r/u.q))
    (fun j hj => read j (hj.trans_le (u.count_le h _))) last
  unfold passes arithmetic ops
  simpa only [Y,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,
    ite_false,Nat.add_sub_cancel] using b

end Data

end General.Compressed.ClauseField.Scan
