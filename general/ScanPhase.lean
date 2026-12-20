import ScalarScan
import NandSum

/-! Each phase starts from a residue, performs q+1 arithmetic operations
and tests for zero. The only possible boundary values are zero and q.
The latter is absorbing, so the final test implements conjunction. -/
namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def run (q start : ℕ) (op : ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => start % q
  | j+1 => op j (run q start op j) % q

def addr (q : ℕ) (cell : ℕ → ℕ → Pos) (i : ℕ) :=
  let p := cell (i/(q+2)) (i%(q+2))
  NandCode.address q (p.1%q) (p.2%q)

def step (q : ℕ) (ops : ℕ → ℕ → ℕ → ℕ → ℕ) (i a b : ℕ) :=
  let j := i%(q+2)
  if decide (a = q) then q else
  if decide (j = q+1) then (if decide (a = 0) then 0 else q)
  else ops (i/(q+2)) j a b % q

def sample (q : ℕ) (bits : Point) (p : Pos) := value q (p.1%q) (p.2%q) bits

def arithmetic (q : ℕ) (bits : Point) (cell : ℕ → ℕ → Pos)
    (ops : ℕ → ℕ → ℕ → ℕ → ℕ) (r j a : ℕ) :=
  ops r j a (sample q bits (cell r j))

variable {q : ℕ} (cell : ℕ → ℕ → Pos) (ops : ℕ → ℕ → ℕ → ℕ → ℕ)

theorem addr_ok (hq : 0 < q) (i : ℕ) : addr q cell i + q ≤ width q := by
  let p := cell (i/(q+2)) (i%(q+2))
  have b := Nat.mul_le_mul_left q (show p.1%q + 1 ≤ q from Nat.mod_lt _ hq)
  rw [Nat.mul_succ] at b
  have t := Nat.mod_lt p.2 hq
  change q*(p.2%q+q*(p.1%q))+q ≤ q*q*q
  rw [← Nat.mul_succ]
  rw [Nat.mul_comm (q*q)]
  exact Nat.mul_le_mul_left _ (by omega)

theorem step_ok (hq : 0 < q) (i a b : ℕ) : step q ops i a b ≤ q := by
  unfold step
  dsimp only
  split_ifs <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | exact (Nat.mod_lt _ hq).le

theorem run_lt (hq : 0 < q) (a : ℕ) (op : ℕ → ℕ → ℕ) (j : ℕ) : run q a op j < q := by
  cases j <;> rw [run] <;> exact Nat.mod_lt _ hq

variable (bits : Point) (start : ℕ)

def stream (q : ℕ) (i : ℕ) :=
  NandCode.travel bits q start (addr q cell) (step q ops) i

theorem index (r : ℕ) {j : ℕ} (hj : j < q+2) :
    ((q+2)*r+j)/(q+2) = r ∧ ((q+2)*r+j)%(q+2) = j := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt hj,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  exact ⟨rfl,rfl⟩

theorem stream_step (r : ℕ) {j : ℕ} (hj : j < q+2) :
    let a := stream cell ops bits start q ((q+2)*r+j)
    stream cell ops bits start q ((q+2)*r+j+1) =
      if a = q then q else if j = q+1 then (if a = 0 then 0 else q)
      else arithmetic q bits cell ops r j a % q := by
  obtain ⟨d,m⟩ := index r hj
  simp only [stream,NandCode.travel,step,addr,d,m,decide_eq_true_eq]
  rfl

end General.Compressed.ClauseField.Scan
