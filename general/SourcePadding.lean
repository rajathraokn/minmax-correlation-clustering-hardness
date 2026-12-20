import ProductGame
import TreeMachine

/-! A uniform choice of input size, soundness denominator and bit budget. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def paddedSize (A C : ℕ) (φ : CNF ℕ) := (encCNF φ).length + cutoffN A C

theorem paddedSize_large (A C : ℕ) (φ : CNF ℕ) : cutoffN A C ≤ paddedSize A C φ :=
  Nat.le_add_left _ _

theorem paddedSize_length (A C : ℕ) (φ : CNF ℕ) : (encCNF φ).length ≤ paddedSize A C φ :=
  Nat.le_add_right _ _

theorem paddedSize_poly (A C : ℕ) : ComputableInPolyTime (paddedSize A C) encCNF encUnary :=
  unary_add' (encoding_length encCNF) (const _)

private theorem count_prefix (k n : ℕ) :
    ((List.range n).filter fun i => decide (i < k)).length = min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,List.length_append,ih]
    by_cases h : n < k <;> simp [h] <;> omega

/-- Count positive candidates, so the result needs no predecessor operation. -/
theorem unary_sourceG (C : ℕ) : ComputableInPolyTime (sourceG C) encUnary encUnary := by
  let test := fun b i : ℕ => decide ((i+1)^(C+1) ≤ b)
  have eq (b : ℕ) : sourceG C b = ((List.range b).filter (test b)).length := by
    obtain ⟨le,fit,hi⟩ := sourceG_spec C b
    have e : test b = fun i => decide (i < sourceG C b) := by
      funext i
      simp only [test,decide_eq_decide]
      constructor
      · intro h
        by_contra! h'
        exact hi.not_ge ((Nat.pow_le_pow_left (Nat.succ_le_succ h') _).trans h)
      · exact fun h => (Nat.pow_le_pow_left (Nat.succ_le_of_lt h) _).trans fit
    rw [e,count_prefix,min_eq_right le]
  change ComputableInPolyTime (fun b => sourceG C b) encUnary encUnary
  simp_rw [eq]
  exact length_list' (filterWithInput (test := test) (unary_range' id')
    (unary_le' ((unary_pow (C+1)).comp (unary_add' (snd encUnary encUnary) (const 1)))
      (fst encUnary encUnary)))

def denominator (A C : ℕ) (φ : CNF ℕ) := sourceG C (scale (paddedSize A C φ))

theorem denominator_poly (A C : ℕ) :
    ComputableInPolyTime (denominator A C) encCNF encUnary :=
  (unary_sourceG C).comp (unary_scale.comp (paddedSize_poly A C))

theorem bitBudget_poly (A C : ℕ) :
    ComputableInPolyTime (fun φ => A * denominator A C φ ^ C) encCNF encUnary :=
  unary_mul' (const A) ((unary_pow C).comp (denominator_poly A C))

end General.Compressed
