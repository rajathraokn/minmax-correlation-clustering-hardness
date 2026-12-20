import PlaneFinish

/-! Make all losses after the two-dimensional theorem explicit.
The field exponent of that theorem may be arbitrarily large but
must be fixed independently of the input. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

theorem LineRoom.of_mass {q : ℕ} {t β : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (hb : 0 ≤ β)
    (hb' : β ≤ 1) (mass : 8*((d : ℝ)+2) ≤ β*q*t^4) : LineRoom d q t β := by
  have b : β*q*t^4 ≤ β*q*t^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht' (by decide : 2 ≤ 4)) (by positivity)
  have c : β*q*t^2 ≤ t^2*q := by
    linarith only [mul_le_mul_of_nonneg_right hb' (show 0 ≤ (q : ℝ)*t^2 by positivity)]
  have e : t^2*(q : ℝ) ≤ t*q :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one ht.le ht' (by decide : 2 ≠ 0)) (by positivity)
  have hd : 0 ≤ (d : ℝ) := by positivity
  exact ⟨ht,hb,hb',by linarith,by linarith,by linarith,by linarith⟩

set_option exponentiation.threshold 300 in
theorem plane_size {L q : ℕ} (hl : 2 ≤ L) (hd : d ≤ L^10) (hq : L^268 ≤ q) :
    12288*(d+2)^4*(20*L)^35 ≤ q := by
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
  calc
    _ ≤ L^14 * (L^11)^4 * (L^6)^35 := Nat.mul_le_mul
      (Nat.mul_le_mul (le_trans (by decide : 12288 ≤ 2^14) (Nat.pow_le_pow_left hl 14))
        (Nat.pow_le_pow_left deg _)) (Nat.pow_le_pow_left b _)
    _ ≤ q := by rw [← pow_mul,← pow_mul,← pow_add,← pow_add]; exact hq

theorem plane_room {L q : ℕ} (hl : 2 ≤ L) (hd : d ≤ L^10) (hq : L^268 ≤ q) :
    let ε := 1 / (20*(L : ℝ))
    LineRoom d q (ε^8/2) (rowBudget d ε / 3) := by
  have lp : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let ε := 1 / (20*(L : ℝ))
  have ep : 0 < ε := by unfold ε; positivity
  have eu : ε ≤ 1 := by
    have : (2:ℝ) ≤ L := by exact_mod_cast hl
    unfold ε
    field_simp
    linarith
  refine LineRoom.of_mass (by positivity) ?_ ?_ ?_ ?_
  · linarith only [pow_le_one₀ ep.le eu (n := 8)]
  · unfold rowBudget noiseBudget
    positivity
  · have h : (1:ℝ) ≤ ((d : ℝ)+2)^3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])
    change rowBudget d ε / 3 ≤ 1
    unfold rowBudget noiseBudget
    field_simp
    linarith only [h,pow_le_one₀ ep.le eu (n := 3)]
  · have bound : 12288*((d:ℝ)+2)^4*(20*(L:ℝ))^35 ≤ q := by exact_mod_cast plane_size hl hd hq
    unfold rowBudget noiseBudget
    field_simp
    linarith only [bound]

end General.Compressed.LineTest
