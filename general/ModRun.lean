import Coordinate
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime

/-! Select a field in polynomial time and evaluate bit polynomials by
Horner's rule. The running residue stays below the unary modulus. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

def fieldSize (m r : ℕ) := Cslib.bertrandPrime ((m+1)*(r+1)^2)

theorem fieldSize_bounds (m r : ℕ) :
    (fieldSize m r).Prime ∧ (m+1)*(r+1)^2 < fieldSize m r ∧
    fieldSize m r ≤ 2*((m+1)*(r+1)^2) :=
  Cslib.bertrandPrime_spec (by positivity)

theorem fieldSize_distance (m r : ℕ) :
    (m : ℝ) ≤ (1 / ((r:ℝ)+1))^2 * fieldSize m r := by
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.mul_le_mul_right ((r+1)^2) (Nat.le_succ m)).trans
    (fieldSize_bounds m r).2.1.le

variable {X : Type} {ι : X ↪ List Bool} {m r p t : X → ℕ} {w : X → Point}

theorem fieldSize_poly (width : ComputableInPolyTime m ι encUnary)
    (rate : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun x => fieldSize (m x) (r x)) ι encUnary :=
  unary_bertrandPrime (unary_mul' (unary_add' width (const 1))
    ((unary_pow 2).comp (unary_add' rate (const 1))))

private def updateResidue (z : ℕ × ℕ) (n : ℕ) (b : Bool) :=
  ((if b then 1 else 0) + z.2 * n) % z.1

private theorem update_poly :
    ComputableInPolyTime (fun z : ((ℕ × ℕ) × ℕ) × Bool => updateResidue z.1.1 z.1.2 z.2)
      (encProd (encProd (encProd encUnary encUnary) encUnary) encBool) encUnary := by
  let U := encProd (encProd encUnary encUnary) encUnary
  have z := fst U encBool
  exact unary_mod' (unary_add' (ComputableInPolyTime.ite (snd U encBool) (const 1) (const 0))
    (unary_mul' z.fst'.snd' z.snd')) z.fst'.fst'

theorem horner_poly
    (prime : ComputableInPolyTime p ι encUnary) (pos : ∀ x, 0 < p x)
    (coord : ComputableInPolyTime t ι encUnary) (word : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => (w x).foldr
      (fun b n => ((if b then 1 else 0) + t x * n) % p x) 0) ι encUnary := by
  simp_rw [List.foldr_eq_foldl_reverse]
  refine foldlWith_inv (step := updateResidue) (prime.prod coord)
    ((listReverse encBool).comp word) (const 0) update_poly
    (fun x n => n < p x) pos (fun x _ _ _ _ => Nat.mod_lt _ (pos x))
    prime.polyBounded_length ?_
  intro x n h
  simpa using h.le

end General.Compressed
