import PackTime
import AlphabetRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary

/-! Polynomial-time computation of the low-order bits of a field residue.
The bits are produced one position at a time over a unary range, so the
machine never enumerates the `2 ^ m` points of the cube. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

/-- The first `m` bits of the residue of `w` at `t` modulo `p`, when `m` bits suffice to
hold every residue; otherwise the word is passed through unchanged. -/
def fieldWord (m p t : ℕ) (w : Point) : Point :=
  if Nat.log 2 p + 1 ≤ m then List.ofFn (fun i : Fin m => (residue p t w).testBit i.val) else w

theorem testBitRow_eq (m n : ℕ) :
    List.ofFn (fun i : Fin m => n.testBit i.val) = (List.range m).map n.testBit := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

variable {X : Type} {ι : X ↪ List Bool}

/-- The first `m` binary digits of a binary natural, with `m` in unary. -/
theorem testBitRow_poly {m n : X → ℕ}
    (dim : ComputableInPolyTime m ι encUnary) (num : ComputableInPolyTime n ι encNat) :
    ComputableInPolyTime (fun x => List.ofFn (fun i : Fin (m x) => (n x).testBit i.val))
      ι encPoint := by
  have z : ComputableInPolyTime (fun p => p) (encProd ι encUnary) (encProd ι encUnary) := id'
  have row : ComputableInPolyTime (fun p : X × ℕ => (n p.1).testBit p.2)
      (encProd ι encUnary) encBool := binary_testBit (num.comp z.fst') z.snd'
  have m' := mapWithInput (f := fun (x : X) (i : ℕ) => (n x).testBit i)
    (list := fun x => List.range (m x)) (unary_range' dim) row
  simp_rw [testBitRow_eq]
  exact m'

theorem residue_poly {p t : X → ℕ} {w : X → Point}
    (prime : ComputableInPolyTime p ι encUnary) (pos : ∀ x, 0 < p x)
    (coord : ComputableInPolyTime t ι encUnary) (word : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => residue (p x) (t x) (w x)) ι encUnary :=
  horner_poly prime pos coord word

theorem fieldWord_poly {m p t : X → ℕ} {w : X → Point}
    (dim : ComputableInPolyTime m ι encUnary) (prime : ComputableInPolyTime p ι encUnary)
    (pos : ∀ x, 0 < p x) (coord : ComputableInPolyTime t ι encUnary)
    (word : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => fieldWord (m x) (p x) (t x) (w x)) ι encPoint := by
  have cond : ComputableInPolyTime (fun x => decide (Nat.log 2 (p x) + 1 ≤ m x)) ι encBool :=
    unary_le' (unary_add' (unary_log_two.comp prime) (const 1)) dim
  have bits := testBitRow_poly dim
    (unary_to_binary.comp (residue_poly prime pos coord word))
  have h := ComputableInPolyTime.ite cond bits word
  have e : (fun x => fieldWord (m x) (p x) (t x) (w x)) = fun x =>
      if decide (Nat.log 2 (p x) + 1 ≤ m x) = true then
        List.ofFn (fun i : Fin (m x) => (residue (p x) (t x) (w x)).testBit i.val)
      else w x := by
    funext x
    simp only [fieldWord, decide_eq_true_eq]
  rw [e]
  exact h

end General.Compressed

