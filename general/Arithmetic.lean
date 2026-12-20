import Construction
import Parameters

/-! A polynomial bound on the number of vertices, including N padding
vertices and at most two endpoints per emitted edge record. -/
namespace General.Compressed

variable {N x y i j : ℕ}

private theorem times (hx : x ≤ N^i) (hy : y ≤ N^j) : x*y ≤ N^(i+j) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hx hy

private theorem plus (hN : 2 ≤ N) (hx : x ≤ N^i) (hy : y ≤ N^j) :
    x+y ≤ N^(max i j + 1) := by
  have pos : 0 < N := by omega
  rw [Nat.pow_succ]
  refine (Nat.add_le_add (hx.trans (Nat.pow_le_pow_right pos (le_max_left i j)))
    (hy.trans (Nat.pow_le_pow_right pos (le_max_right i j)))).trans ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ hN

theorem order_bound {N M m d : ℕ} (hN : 2 ≤ N) (hm : m ≤ scale N) (hM : M ≤ N^d) :
    N + 2 * (frameSize (scale N) + (M*2 + M * cap (scale N)) * wires (scale N) +
      (M*2 * total (scale N) m M) * testSize (scale N)) ≤ N^(2*d + 80) := by
  let b := scale N
  have pos : 0 < N := by omega
  have one : 1 ≤ N^0 := by simp
  have two : 2 ≤ N^1 := by simpa using hN
  have self : N ≤ N^1 := by simp
  have next : b + 1 ≤ N^1 := by
    rw [Nat.pow_one]
    have low : b ≤ Nat.log 2 N := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
    exact (Nat.succ_le_succ low).trans (Nat.log_lt_self 2 pos.ne')
  have small : b ≤ N^1 := (Nat.le_succ _).trans next
  have hc : cap b ≤ N^32 := scale_poly hN 8
  have ht : (b+1)^(2*(b+1)*m) ≤ N^8 := by
    apply le_trans _ (scale_poly hN 2)
    apply Nat.pow_le_pow_right (Nat.succ_pos b)
    rw [Nat.pow_two, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (hm.trans (Nat.le_succ _))
  have tests : total b m M ≤ N^(d+42) := by
    refine (plus hN hc (times (times (plus hN hM one) hc) ht)).trans ?_
    exact Nat.pow_le_pow_right pos (by omega)
  have wire : wires b ≤ N^4 := times (plus hN (times two small) one) two
  have stars := times next (plus hN wire one)
  have frame : frameSize b ≤ N^7 := plus hN stars one
  have test : testSize b ≤ N^7 := plus hN wire stars
  have links := times (plus hN (times hM two) (times hM hc)) wire
  have copies := times (times (times hM two) tests) test
  refine (plus hN self (times two (plus hN (plus hN frame links) copies))).trans ?_
  exact Nat.pow_le_pow_right pos (by omega)

end General.Compressed
