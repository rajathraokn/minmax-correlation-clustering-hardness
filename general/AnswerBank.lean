import NandBankTime
import ScalarQuery
import FieldOuter

/-! Precompute each compressed answer bit for the q possible symbols.
One priority lookup suffices per bit, even on malformed views. -/
namespace General.Compressed.ClauseField
open Turing.MultiTapeTM ComputableInPolyTime

def addr (q m p r : ℕ) :=
  let j := r / width q / p
  q*(j%q + q*(3+m+j/q))

def entryBit (q p r y : ℕ) :=
  (fieldWord (width q) p (r / width q % p) (output q (y%q))).getD (r % width q) false

def answerCode (c : NandCode) (q m s p : ℕ) :=
  NandCode.install c q (addr q m p) (entryBit q p) (s*q*p*width q)

def answerPort (c : NandCode) (q j a : ℕ) :=
  NandCode.portAt (NandCode.wires c) q (j*width q + a)

theorem addr_le {q m s p r : ℕ} (hq : 0 < q) (hp : 0 < p) (room : 3+m+s ≤ q)
    (hr : r < s*q*p*width q) : addr q m p r + q ≤ width q := by
  have hw : 0 < width q := by unfold width; positivity
  have j := (Nat.div_lt_iff_lt_mul hp).mpr ((Nat.div_lt_iff_lt_mul hw).mpr hr)
  let a := r / width q / p
  have row : 3+m+a/q < q := by
    have := (Nat.div_lt_iff_lt_mul hq).mpr j
    unfold a
    omega
  have col : a%q + q*(3+m+a/q) < q*q := calc
    _ < q + q*(3+m+a/q) := Nat.add_lt_add_right (Nat.mod_lt _ hq) _
    _ = q*(3+m+a/q+1) := by ring
    _ ≤ q*q := Nat.mul_le_mul_left q row
  change q*(a%q + q*(3+m+a/q)) + q ≤ q*q*q
  rw [← Nat.mul_succ,Nat.mul_comm (q*q)]
  exact Nat.mul_le_mul_left _ col

theorem bit_index {m j a : ℕ} (h : a < m) :
    (j*m+a)/m = j ∧ (j*m+a)%m = a := by
  rw [Nat.add_comm,Nat.mul_comm j,Nat.add_mul_div_left _ _ (by omega : 0 < m),
    Nat.div_eq_of_lt h,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨rfl,rfl⟩

theorem entryBit_spec {q m s p j a : ℕ} (hp : 0 < p) (hj : j < s*q*p)
    (ha : a < width q) (x : Point) :
    let r := j*width q+a
    entryBit q p r ((NandCode.reads x (addr q m p r) q).idxOf true) =
      (fieldWord (width q) p (j%p) (readRow q m s (j/p) x)).getD a false := by
  obtain ⟨d,u⟩ := bit_index (j := j) ha
  have small := (Nat.div_lt_iff_lt_mul hp).mpr hj
  simp only [entryBit,addr,d,u,readRow,decide_eq_true_eq,not_le.mpr small,ite_false]
  rfl

variable {X : Type} {ι : X ↪ List Bool} {q m s p r y : X → ℕ}

theorem addr_time (hq : ComputableInPolyTime q ι encUnary)
    (hm : ComputableInPolyTime m ι encUnary) (hp : ComputableInPolyTime p ι encUnary)
    (hr : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun z => addr (q z) (m z) (p z) (r z)) ι encUnary := by
  have j := unary_div' (unary_div' hr (width_time hq)) hp
  exact unary_mul' hq (unary_add' (unary_mod' j hq) (unary_mul' hq
    (unary_add' (unary_add' (const 3) hm) (unary_div' j hq))))

theorem entryBit_time (hq : ComputableInPolyTime q ι encUnary)
    (hp : ComputableInPolyTime p ι encUnary) (pos : ∀ z, 0 < p z)
    (hr : ComputableInPolyTime r ι encUnary) (hy : ComputableInPolyTime y ι encUnary) :
    ComputableInPolyTime (fun z => entryBit (q z) (p z) (r z) (y z)) ι encBool := by
  have w := width_time hq
  exact listGetDWithInput (fieldWord_poly w hp pos (unary_mod' (unary_div' hr w) hp)
    (output_time hq (unary_mod' hy hq))) (unary_mod' hr w) false

theorem answerCode_time {c : X → NandCode} (hc : ComputableInPolyTime c ι encNand)
    (hq : ComputableInPolyTime q ι encUnary) (hm : ComputableInPolyTime m ι encUnary)
    (hs : ComputableInPolyTime s ι encUnary)
    (hp : ComputableInPolyTime p ι encUnary) (pos : ∀ z, 0 < p z) :
    ComputableInPolyTime (fun z => answerCode (c z) (q z) (m z) (s z) (p z)) ι encNand := by
  have u := fst ι encUnary
  have v := fst ι encPos
  have w := snd ι encPos
  exact NandCode.install_time hc hq
    (base := fun z => addr (q z) (m z) (p z)) (f := fun z => entryBit (q z) (p z))
    (addr_time (hq.comp u) (hm.comp u) (hp.comp u) (snd _ _))
    (entryBit_time (hq.comp v) (hp.comp v) (fun z => pos z.1) w.fst' w.snd')
    (unary_mul' (unary_mul' (unary_mul' hs hq) hp) (width_time hq))

theorem answerPort_time {c : X → NandCode} (hc : ComputableInPolyTime c ι encNand)
    (hq : ComputableInPolyTime q ι encUnary) :
    ComputableInPolyTime (fun z : X × Pos => answerPort (c z.1) (q z.1) z.2.1 z.2.2)
      (encProd ι encPos) encUnary := by
  have u := fst ι encPos
  have v := snd ι encPos
  have n := unary_add' hc.fst' (length_list' hc.snd'.snd')
  exact NandCode.portAt_time (n.comp u) (hq.comp u)
    (unary_add' (unary_mul' v.fst' ((width_time hq).comp u)) v.snd')

end General.Compressed.ClauseField
