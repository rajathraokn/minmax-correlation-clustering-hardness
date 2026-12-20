import PowerWire

/-! A logarithmic walk gives reciprocal error. Both the walk length and
the number of ports are uniform even when the target varies with the input. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

def walkLength (b r : ℕ) := b * (Nat.log 2 (r+1) + 1)

theorem walk_error {ε : ℝ} (hn : 0 ≤ ε) {b : ℕ} (h : ε^b ≤ 1/2) (r : ℕ) :
    ε ^ walkLength b r ≤ 1 / ((r : ℝ)+1) := by
  let t := Nat.log 2 (r+1) + 1
  have large : (r : ℝ) + 1 ≤ 2^t := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r+1)).le
  rw [walkLength,pow_mul]
  calc (ε^b)^t ≤ ((1:ℝ)/2)^t := by gcongr
       _ = 1 / (2:ℝ)^t := by rw [div_pow,one_pow]
       _ ≤ _ := one_div_le_one_div_of_le (by positivity) large

theorem walk_degree_bound (k b r : ℕ) :
    k ^ walkLength b r ≤ ((r+1)*2) ^ (Nat.log 2 (k^b)+1) := by
  let c := Nat.log 2 (k^b)+1
  let t := Nat.log 2 (r+1)+1
  have h : k^b ≤ 2^c := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have u : 2^t ≤ (r+1)*2 := by
    rw [show t = Nat.log 2 (r+1)+1 from rfl,pow_succ]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self _ (Nat.succ_ne_zero _))
  rw [walkLength,pow_mul]
  calc (k^b)^t ≤ (2^c)^t := Nat.pow_le_pow_left h _
       _ = (2^t)^c := by rw [← pow_mul, Nat.mul_comm, pow_mul]
       _ ≤ _ := Nat.pow_le_pow_left u _

variable {X : Type} {ι : X ↪ List Bool} {r : X → ℕ}

theorem walkLength_poly (b : ℕ) (rate : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun x => walkLength b (r x)) ι encUnary :=
  unary_mul' (const b) (unary_add' (unary_log_two.comp (unary_add' rate (const 1))) (const 1))

theorem walk_budget (k b : ℕ) (rate : ComputableInPolyTime r ι encUnary) :
    PolyBounded (fun x => (ι x).length) (fun x => k ^ walkLength b (r x)) := by
  have h : PolyBounded (fun x => (ι x).length) r := by simpa using rate.polyBounded_length
  exact ((((h.add (PolyBounded.const 1)).mul (PolyBounded.const 2)).pow
    (Nat.log 2 (k^b)+1))).mono fun x => walk_degree_bound k b (r x)

end General.Compressed
