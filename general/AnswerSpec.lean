import AnswerBank
import ViewProgram

namespace General.Compressed.ClauseField
open Turing.MultiTapeTM

theorem rowProgram {q m s p i w : ℕ} (hq : 0 < q) (hp : 0 < p) (room : 3+m+s ≤ q)
    (T : ViewTest (width q)) (slots : T.slots = s*q)
    (read : ∀ j x, readRow q m s j (List.ofFn x) = List.ofFn (T.answer i j x))
    (ok : ℕ → Point → Bool) (c : NandCode) (wf : NandCode.WF c) (inputs : c.1 = width q)
    (acc : ∀ x : Cube c.1, NandCode.output c x = ok i (List.ofFn x)) :
    NandCode.Evaluates (answerCode c q m s p) (answerPort c q) w
      (T.expand p (fieldBits p)) ok i := by
  have fits (r : ℕ) (hr : r < s*q*p*width q) : addr q m p r + q ≤ c.1 :=
    (addr_le hq hp room hr).trans_eq inputs.symm
  have bound (j a : ℕ) (hj : j < (T.expand p (fieldBits p)).slots) (ha : a < min w (width q)) :
      j*width q+a < s*q*p*width q := by
    change j < T.slots*p at hj
    rw [slots] at hj
    exact (Nat.add_lt_add_left (lt_min_iff.mp ha).2 _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj)
  refine ⟨NandCode.install_wf wf fits,inputs,fun x => (NandCode.install_accept wf x).trans
    (acc x),?_,?_⟩
  · intro j hj a ha
    rw [answerCode,NandCode.install_size]
    exact NandCode.port_lt (bound j a hj ha)
  · intro x y he j hj a ha
    have wire := NandCode.install_wire (f := entryBit q p) wf fits x (bound j a hj ha)
    change j < T.slots*p at hj
    rw [slots] at hj
    have lt := (lt_min_iff.mp ha).2
    change List.ofFn (n := c.1) x = List.ofFn y.val at he
    rw [he,entryBit_spec hp hj lt,read,fieldWord_ofFn,getD_ofFn_lt _ _ lt] at wire
    exact wire

theorem scalar_program {N : ℕ} (k : ℕ) (φ : Cslib.Logic.PL.CNF ℕ)
    (h : 4 ≤ N) (size : (Cslib.Complexity.encCNF φ).length ≤ N)
    (i w p : ℕ) (hp : 0 < p) (c : NandCode) (wf : NandCode.WF c)
    (inputs : c.1 = width (scalarPrime k N))
    (acc : ∀ x : Cube c.1, NandCode.output c x = (matrix k φ h size).check i (List.ofFn x)) :
    NandCode.Evaluates (answerCode c (scalarPrime k N) (dim N) (rows k N) p)
      (answerPort c (scalarPrime k N)) w ((matrix k φ h size).test.expand p (fieldBits p))
      (matrix k φ h size).check i :=
  rowProgram (primeFact k N).out.pos hp (scalar_bounds k h).2.1 _
    rfl (read_spec k φ h size i) _ c wf inputs acc

end General.Compressed.ClauseField
