import ScalarBi
import PlaneDrop
import PlaneBox

namespace General.Compressed.ClauseField
open LineTest
set_option exponentiation.threshold 300

theorem box_budget {L q d : ℕ} (hl : 2 ≤ L) (hd : d ≤ L^10) (hq : L^268 ≤ q) :
    ∃ m : ℕ, q^2 < m^3 ∧ m < q ∧ 384*(d+2)^4*(20*L)^4*m ≤ q := by
  have pos : 0 < L := by omega
  have deg : d+2 ≤ L^11 := by
    have := Nat.pow_le_pow_right pos (by decide : 1 ≤ 10)
    rw [pow_one] at this
    have b := Nat.mul_le_mul_left (L^10) hl
    rw [show (11 : ℕ) = 10+1 from rfl,pow_succ]
    omega
  have b : 20 * L ≤ L^6 := calc
    _ ≤ L^5 * L := Nat.mul_le_mul_right _ (le_trans (by decide : 20 ≤ 2^5)
      (Nat.pow_le_pow_left hl _))
    _ = L^6 := (pow_succ L 5).symm
  have coef : 384*(d+2)^4*(20*L)^4 ≤ L^77 := calc
    _ ≤ L^9 * (L^11)^4 * (L^6)^4 := Nat.mul_le_mul
      (Nat.mul_le_mul (le_trans (by decide : 384 ≤ 2^9) (Nat.pow_le_pow_left hl 9))
        (Nat.pow_le_pow_left deg _)) (Nat.pow_le_pow_left b _)
    _ = _ := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
  let m := q/L^80 + 1
  have large (k : ℕ) (hk : k ≤ 268) : L^k ≤ q := (Nat.pow_le_pow_right pos hk).trans hq
  have pq : 0 < q := lt_of_lt_of_le (by positivity) (large 80 (by decide))
  have lower : q < m*L^80 := by
    unfold m
    rw [Nat.add_mul,one_mul]
    rw [Nat.mul_comm (q/L^80)]
    have := Nat.mod_add_div q (L^80)
    have := Nat.mod_lt q (show 0 < L^80 by positivity)
    omega
  have upper : L^80*m ≤ 2*q := by
    unfold m
    rw [Nat.mul_add,Nat.mul_one]
    have := Nat.mul_div_le q (L^80)
    have := large 80 (by decide)
    omega
  have four : 4*L^77*m ≤ 2*q := by
    refine le_trans (Nat.mul_le_mul_right _ ?_) upper
    rw [show (80:ℕ) = 3+77 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ ((by decide : 4 ≤ 2^3).trans (Nat.pow_le_pow_left hl 3))
  refine ⟨m,?_,?_,?_⟩
  · have c := Nat.pow_lt_pow_left lower (by decide : 3 ≠ 0)
    rw [mul_pow,← pow_mul] at c
    have le := Nat.mul_le_mul_left (m^3) (large (80*3) (by decide))
    apply lt_of_mul_lt_mul_right _ pq.le
    rw [← pow_succ]
    exact c.trans_le le
  · have le := Nat.mul_le_mul_right m (show 1 ≤ L^77 from Nat.one_le_pow _ _ pos)
    rw [Nat.mul_assoc] at four
    omega
  · rw [Nat.mul_assoc] at four
    exact (Nat.mul_le_mul_right m coef).trans (by omega)

end General.Compressed.ClauseField
