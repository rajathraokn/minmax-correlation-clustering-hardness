import Runtime
import Parameters
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration

/-! Uniform Cartesian powers under a polynomial output-count bound. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {α X : Type}

private def prependAll (A : List α) (W : List (List α)) :=
  A.flatMap fun a => W.map (a :: ·)

def tuples (A : List α) (r : ℕ) := (prependAll A)^[r] [[]]

theorem tuples_succ (A : List α) (r : ℕ) :
    tuples A (r+1) = A.flatMap fun a => (tuples A r).map (a :: ·) :=
  Function.iterate_succ_apply' _ _ _

theorem tuples_length (A : List α) (r : ℕ) : (tuples A r).length = A.length ^ r := by
  induction r with
  | zero => simp [tuples]
  | succ r ih =>
    have eq (B : List α) :
        (B.flatMap fun a => (tuples A r).map (a :: ·)).length = A.length ^ r * B.length := by
      induction B with
      | nil => simp
      | cons a B h => simp [h,ih,Nat.mul_succ,Nat.add_comm]
    rw [tuples_succ,eq,pow_succ]

theorem tuples_mem (A : List α) (r : ℕ) (w : List α) :
    w ∈ tuples A r ↔ w.length = r ∧ ∀ a ∈ w, a ∈ A := by
  induction r generalizing w with
  | zero => simp [tuples]; grind
  | succ r ih =>
    rw [tuples_succ]
    cases w <;> simp [ih]
    grind

private theorem prepend_poly (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun x : List α × List (List α) => prependAll x.1 x.2)
      (encProd (encList enc) (encList (encList enc))) (encList (encList enc)) := by
  let U := encProd (encList enc) (encList (encList enc))
  let V := encProd U enc
  unfold prependAll
  exact flatMapWithInput (fst _ _) (mapWithInput (fst U enc).snd'
    (cons' (fst V (encList enc)).snd' (snd V (encList enc))))

/-- Both the alphabet and the tuple length may depend on the input. The
maximum with one also bounds the initial state for an empty alphabet. -/
theorem tuples_poly {enc : α ↪ List Bool} {ι : X ↪ List Bool}
    {A : X → List α} {r : X → ℕ}
    (alphabet : ComputableInPolyTime A ι (encList enc))
    (count : ComputableInPolyTime r ι encUnary)
    (card : PolyBounded (fun x => (ι x).length) (fun x => (max 1 (A x).length) ^ r x)) :
    ComputableInPolyTime (fun x => tuples (A x) (r x)) ι (encList (encList enc)) := by
  have hr : PolyBounded (fun x => (ι x).length) r := by
    simpa using count.polyBounded_length
  have row := hr.mul (((PolyBounded.const 2).mul alphabet.polyBounded_length).add
    (PolyBounded.const 1))
  have all := card.mul (((PolyBounded.const 2).mul row).add (PolyBounded.const 1))
  refine iterateWith (step := prependAll) alphabet count (const [[]]) (prepend_poly enc) all ?_
  intro x i hi
  refine (length_encList_le (encList enc) (tuples (A x) i) (b := r x *
    (2 * (encList enc (A x)).length + 1)) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro w hw
    obtain ⟨len,mem⟩ := (tuples_mem _ _ _).mp hw
    exact (length_encList_le enc w (b := (encList enc (A x)).length) fun a ha =>
      SizedListEncoding.length_elem_le _ _ (mem a ha)).trans
        (Nat.mul_le_mul_right _ (len.le.trans hi))
  · rw [tuples_length]
    exact (Nat.pow_le_pow_left (le_max_right 1 _) _).trans
      (Nat.pow_le_pow_right (by omega) hi)

/-- Uniformly enumerate the base-case slot arrays. The parameter C is
fixed, while the actual alphabet and array length come from the input. -/
theorem tuples_scale {enc : α ↪ List Bool} {ι : X ↪ List Bool}
    {A : X → List α} {r N : X → ℕ} (C : ℕ)
    (alphabet : ComputableInPolyTime A ι (encList enc))
    (count : ComputableInPolyTime r ι encUnary)
    (size : ComputableInPolyTime N ι encUnary)
    (pos : ∀ x, 2 ≤ N x)
    (small : ∀ x, (A x).length ≤ (scale (N x)+1)^C)
    (depth : ∀ x, r x ≤ (scale (N x)+1)^2) :
    ComputableInPolyTime (fun x => tuples (A x) (r x)) ι (encList (encList enc)) := by
  have hn : PolyBounded (fun x => (ι x).length) N := by simpa using size.polyBounded_length
  refine tuples_poly alphabet count ((hn.pow (4*C)).mono ?_)
  intro x
  have p := Nat.pow_pos (n := C) (Nat.succ_pos (scale (N x)))
  apply le_trans (Nat.pow_le_pow_left (max_le p (small x)) (r x))
  apply le_trans (Nat.pow_le_pow_right p (depth x))
  rw [← Nat.pow_mul]
  exact scale_poly (pos x) C

/-- All m-bit labels, with variable m bounded by the game dimension. -/
theorem cube_poly {ι : X ↪ List Bool} {m N : X → ℕ}
    (dim : ComputableInPolyTime m ι encUnary)
    (size : ComputableInPolyTime N ι encUnary)
    (pos : ∀ x, 2 ≤ N x) (bound : ∀ x, m x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => tuples [false,true] (m x)) ι
      (encList (encList encBool)) := by
  have hn : PolyBounded (fun x => (ι x).length) N := by simpa using size.polyBounded_length
  refine tuples_poly (const _) dim (hn.mono ?_)
  intro x
  change 2 ^ m x ≤ N x
  exact Nat.pow_le_of_le_log (by have := pos x; omega)
    ((bound x).trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)))

end General.Compressed
