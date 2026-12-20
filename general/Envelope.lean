import Bounds

/-! A uniform bound on the recursive number of probes or separators. -/
namespace General.Compressed

variable {b m : ℕ}

private theorem base_le (hb : 1 ≤ b) :
    base b ≤ (b+1)^(7*b*(b+1) + 1) := by
  have two : 2 ≤ b+1 := by omega
  have c : 2 * cutoff b + 1 ≤ (b+1)^7 := by
    have hc := Nat.pow_le_pow_left two 3
    have one : 1 ≤ (b+1)^4 := Nat.one_le_pow _ _ (by omega)
    unfold cutoff
    calc
      _ ≤ 8 * (b+1)^4 := by omega
      _ ≤ (b+1)^3 * (b+1)^4 := Nat.mul_le_mul_right _ hc
      _ = _ := (pow_add (b+1) 3 4).symm
  have bound (j : ℕ) (hj : j ≤ b+1) :
      ((2 * cutoff b + 1)^b)^j ≤ (b+1)^(7*b*(b+1)) := by
    rw [pow_mul (b+1) (7*b), pow_mul (b+1) 7]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left c b) j).trans
      (Nat.pow_le_pow_right (Nat.pow_pos (Nat.pow_pos (Nat.succ_pos b))) hj)
  unfold base
  rw [pow_mul (2 * cutoff b + 1) b b]
  refine (Nat.add_le_add (bound _ le_rfl) (bound b (by omega))).trans ?_
  rw [← Nat.mul_two, pow_succ]
  exact Nat.mul_le_mul_left _ two

/-- Each new level has at most (b+1)^(2 b (b+1)) local tests. -/
private theorem local_le (hb : 1 ≤ b) (hm : m+1 ≤ b) :
    (2^(m+1)+1)^b * (2^m)^(b+1) ≤ (b+1)^(2*b*(b+1)) := by
  have two : 2 ≤ b+1 := by omega
  have x : 2^(m+1)+1 ≤ (b+1)^(b+1) := by
    have h : 1 ≤ 2^(m+1) := Nat.one_le_pow _ _ (by decide)
    calc
      _ ≤ 2^(m+1) * 2 := by omega
      _ = 2^(m+1+1) := (pow_succ _ _).symm
      _ ≤ (b+1)^(b+1) := (Nat.pow_le_pow_left two _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
  have y : 2^m ≤ (b+1)^b := (Nat.pow_le_pow_left two _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  refine (Nat.mul_le_mul (Nat.pow_le_pow_left x b) (Nat.pow_le_pow_left y (b+1))).trans ?_
  rw [← pow_mul, ← pow_mul, ← pow_add, show (b+1)*b+b*(b+1) = 2*b*(b+1) by ring]

/-- At each level allow a factor of (b+1)^(b+1) to cover the recursive
copies and both nonrecursive terms. -/
private theorem levels (hb : 1 ≤ b) (hm : m ≤ b) :
    budget b m ≤ (b+1)^(7*b*(b+1) + 1 + m*(b+1)) := by
  induction m with
  | zero => simpa [budget] using base_le hb
  | succ m ih =>
    let e := 7*b*(b+1) + 1 + m*(b+1)
    have hbase : base b ≤ (b+1)^e :=
      (base_le hb).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right ..))
    have hlocal : (2^(m+1)+1)^b * (2^m)^(b+1) ≤ (b+1)^e := by
      have h := Nat.mul_le_mul_right (b+1) (show 2*b ≤ 7*b by omega)
      exact (local_le hb hm).trans (Nat.pow_le_pow_right (by omega) (by unfold e; omega))
    have y : 2^m ≤ (b+1)^b := (Nat.pow_le_pow_left (show 2 ≤ b+1 by omega) _).trans
      (Nat.pow_le_pow_right (by omega) (by omega))
    have mul : 2 + 2^m ≤ (b+1)^(b+1) := by
      have h : 2 ≤ (b+1)^b :=
        (show 2 ≤ b+1 by omega).trans (by simpa using Nat.pow_le_pow_right (Nat.succ_pos b) hb)
      rw [pow_succ]
      exact (show 2 + 2^m ≤ (b+1)^b * 2 by omega).trans (Nat.mul_le_mul_left _ (by omega))
    rw [budget, Nat.succ_mul m (b+1), ← Nat.add_assoc, pow_add (b+1) _ (b+1)]
    refine (Nat.add_le_add (Nat.add_le_add hbase hlocal)
      (Nat.mul_le_mul_left _ (ih (by omega)))).trans ?_
    calc
      _ = (b+1)^e * (2 + 2^m) := by unfold e; ring
      _ ≤ _ := Nat.mul_le_mul_left _ mul

theorem budget_le (hb : 1 ≤ b) (hm : m ≤ b) :
    budget b m ≤ (b+1)^(8*(b+1)^2) := by
  apply (levels hb hm).trans
  apply Nat.pow_le_pow_right (by omega)
  calc
    _ ≤ 7*b*(b+1) + 1 + b*(b+1) := Nat.add_le_add_left (Nat.mul_le_mul_right _ hm) _
    _ ≤ 8*(b+1)^2 := by
      rw [show 8*(b+1)^2 = 7*b*(b+1) + 1 + b*(b+1) + (8*b+7) by ring]
      omega

end General.Compressed
