import AnswerSpec

namespace General.Compressed.ClauseField

def localPower (k e : ℕ) := (19+k)*3 + e
def answerPower (k e : ℕ) := 4 * localPower k e + 10

theorem scalar_cost {N : ℕ} (k e : ℕ) (h : 4 ≤ N) :
    let q := scalarPrime k N
    let B := (side N)^localPower k e
    q ≤ B ∧ rows k N * q ≤ B ∧ width q ≤ B := by
  intro q B
  have p := (primeFact k N).out.pos
  have r : rows k N ≤ q := (Nat.le_add_left _ _).trans (scalar_bounds k h).2.1
  have l := side_large h
  have w : width q ≤ B := (width_bound k h).trans (Nat.pow_le_pow_right (by omega)
    (Nat.le_add_right _ _))
  have a : q*q ≤ width q := Nat.le_mul_of_pos_right _ p
  exact ⟨(Nat.le_mul_of_pos_right _ p).trans (a.trans w),
    (Nat.mul_le_mul_right q r).trans (a.trans w),w⟩

theorem answer_cost {L a q s p : ℕ} {c : NandCode} (m : ℕ) (hl : 2 ≤ L)
    (hq : q ≤ L^a) (hs : s*q ≤ L^a) (hw : width q ≤ L^a)
    (hp : p ≤ L^(a+6)) (hc : NandCode.wires c ≤ L^a) :
    NandCode.wires (answerCode c q m s p) ≤ L^(4*a+10) := by
  have pos : 0 < L := by omega
  have one := Nat.one_le_pow a L pos
  have st : 3+3*q ≤ L^(a+3) := by
    have eight : 8 ≤ L^3 := Nat.pow_le_pow_left hl 3
    rw [pow_add]
    exact le_trans (by omega : 3+3*q ≤ L^a*8) (Nat.mul_le_mul_left _ eight)
  have tail : (3+3*q)*(s*q*p*width q) ≤ L^(4*a+9) := calc
    _ ≤ L^(a+3) * (L^a * L^(a+6) * L^a) :=
      Nat.mul_le_mul st (Nat.mul_le_mul (Nat.mul_le_mul hs hp) hw)
    _ = _ := by
      rw [← pow_add,← pow_add,← pow_add]
      congr 1
      omega
  rw [answerCode,NandCode.install_size,show 4*a+10 = (4*a+9)+1 by omega,pow_succ]
  have b := hc.trans (Nat.pow_le_pow_right pos (by omega : a ≤ 4*a+9))
  exact (add_le_add b tail).trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ hl)

end General.Compressed.ClauseField
