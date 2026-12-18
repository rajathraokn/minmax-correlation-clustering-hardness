import Astra.Encoding

/-!
Cost model for the valid-input reduction. One word holds a vertex or set
identifier, a counter up to the output size, or a pointer. The input is a
random-access vector of triples. The output is a linked list of linked
Boolean rows. Each tag test with field binding, word comparison, decrement,
indexed read, field projection, fixed-size constructor allocation, call
(including a tail jump) and return costs one unit. Function arguments and
captured pointers pass by reference. The two maps can use direct calls to
their respective bodies. Proofs are erased. Pairing results with counts and
updating those counts are instrumentation only. These are abstract word
steps, not bit operations or a bound on the Lean evaluator.
-/

namespace Astra.RXC3

open Vertex
variable {n : Nat} (R : RXC3 n)

/-- Traverse a list once, charging the body of each call separately. -/
private def scan {α β : Type} (f : α → β × Nat) : List α → List β × Nat
  | [] => ([], 2) -- test and return
  | x :: xs =>
    let (y, c) := f x
    let (ys, d) := scan f xs
    (y :: ys, c + d + 5) -- test, body call, recursive call, cons, return

private theorem scan_spec {α β : Type} (f : α → β × Nat) (g : α → β) (c : Nat)
    (h : ∀ x, f x = (g x, c)) (xs : List α) :
    scan f xs = (xs.map g, (c + 5) * xs.length + 2) := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    simp [scan, h, ih, Nat.mul_add]
    omega

/-- Descend through the input rows, prepending each five-vertex block
directly to the accumulator. No separate range or append traversal. -/
private def generate : (k : Nat) → k ≤ n → List (Vertex R.toInstance) →
    List (Vertex R.toInstance) × Nat
  | 0, _, acc => (acc, 2)
  | k + 1, h, acc =>
    let e : Fin n := ⟨k, h⟩
    let r := R.rows[e]
    let next := hub e false :: hub e true ::
      pin e r.a (Or.inl rfl) :: pin e r.b (Or.inr (Or.inl rfl)) ::
      pin e r.c (Or.inr (Or.inr rfl)) :: acc
    let (vs, c) := generate k (Nat.le_of_succ_le h) next
    -- test, decrement, vector read, three projections, five vertices,
    -- five list cells, tail jump
    (vs, c + (1 + 1 + 1 + 3 + 5 + 5 + 1))

private theorem generate_spec (k : Nat) (h : k ≤ n) (acc : List (Vertex R.toInstance)) :
    R.generate k h acc =
      ((List.finRange k).flatMap (fun i => R.block (Fin.castLE h i)) ++ acc, 17 * k + 2) := by
  induction k generalizing acc with
  | zero => simp [generate]
  | succ k ih =>
    simp only [generate, ih, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
      List.flatMap_singleton, List.append_assoc]
    apply Prod.ext
    · rfl
    · simp [Nat.mul_add, Nat.add_assoc]

/-- Two vertex tag tests, one comparison of identifiers, one return. -/
private def cell (x y : Vertex R.toInstance) : Bool × Nat := (R.entry x y, 4)

/-- Generate the vertex list, then scan it once per row and once for
the outer list. The extra five units load the size, initialize the empty
accumulator, call the generator, call the outer scan and return. -/
def run : List (List Bool) × Nat :=
  let (vs, c) := R.generate n (Nat.le_refl n) []
  let (rows, d) := scan (fun x => scan (R.cell x) vs) vs
  (rows, c + d + 5)

theorem run_spec : R.run = (R.matrix, 225 * n ^ 2 + 52 * n + 9) := by
  have he : R.generate n (Nat.le_refl n) [] = (R.enum.all, 17 * n + 2) := by
    simpa [enum] using R.generate_spec n (Nat.le_refl n) []
  have hr (x : Vertex R.toInstance) :
      scan (R.cell x) R.enum.all = (R.enum.all.map (R.entry x), 9 * R.enum.all.length + 2) :=
    scan_spec (R.cell x) (R.entry x) 4 (fun _ => rfl) _
  unfold run
  rw [he]
  simp only [scan_spec _ _ _ hr, enum_length, matrix, Prod.mk.injEq, true_and]
  rw [Nat.add_mul, Nat.add_mul, ← Nat.mul_assoc 9, Nat.mul_mul_mul_comm, Nat.pow_two]
  omega

end Astra.RXC3
