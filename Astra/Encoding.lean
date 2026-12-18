import Astra.Instance

/-! A restricted exact-cover input is a vector of rows, one per element.
Each row lists the three set identifiers containing that element. Counting
incidences gives the same number of sets and elements. -/
namespace Astra

variable {n : Nat}

structure Row (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c

def Row.contains (r : Row n) (t : Fin n) : Prop := t = r.a ∨ t = r.b ∨ t = r.c

instance (r : Row n) (t : Fin n) : Decidable (r.contains t) := by
  unfold Row.contains
  infer_instance

structure RXC3 (n : Nat) where
  rows : Vector (Row n) n
  columns : ∀ t, Three (fun e : Fin n => rows[e].contains t)

namespace RXC3

open Vertex
variable (R : RXC3 n)

def toInstance : Instance (Fin n) (Fin n) where
  inc e := R.rows[e].contains
  row e := ⟨_, _, _, R.rows[e].ab, R.rows[e].ac, R.rows[e].bc, fun _ => Iff.rfl⟩
  col := R.columns

instance (e t : Fin n) : Decidable (R.toInstance.inc e t) :=
  inferInstanceAs (Decidable (R.rows[e].contains t))

/-- The order within a row is two hubs followed by the three pins. -/
def block (e : Fin n) : List (Vertex R.toInstance) :=
  [hub e false, hub e true, pin e R.rows[e].a (Or.inl rfl),
    pin e R.rows[e].b (Or.inr (Or.inl rfl)), pin e R.rows[e].c (Or.inr (Or.inr rfl))]

def element : Vertex R.toInstance → Fin n
  | hub e _ | pin e _ _ => e

theorem mem_block (v : Vertex R.toInstance) (e : Fin n) :
    v ∈ R.block e ↔ R.element v = e := by
  cases v with
  | hub f b => cases b <;> simp [block, element]
  | pin f t h =>
    by_cases hf : f = e
    · subst f
      simpa [block, element, Row.contains] using (show R.rows[e].contains t from h)
    · simp [block, element, hf]

theorem block_nodup (e : Fin n) : (R.block e).Nodup := by
  simp [block]
  exact ⟨⟨R.rows[e].ab, R.rows[e].ac⟩, R.rows[e].bc⟩

def enum : Enum (Vertex R.toInstance) where
  all := (List.finRange n).flatMap R.block
  nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun e _ => R.block_nodup e, List.Pairwise.imp ?_ (List.nodup_finRange n)⟩
    intro e f hef x hx y hy hxy
    subst y
    exact hef (((R.mem_block x e).mp hx).symm.trans ((R.mem_block x f).mp hy))
  mem x := List.mem_flatMap.mpr ⟨_, List.mem_finRange _, (R.mem_block x _).mpr rfl⟩

@[simp] theorem enum_length : R.enum.all.length = 5 * n := by
  simp [enum, List.length_flatMap, block, List.map_const', Nat.mul_comm]

/-- Boolean closed neighborhoods. The diagonal is true by convention. -/
def entry : Vertex R.toInstance → Vertex R.toInstance → Bool
  | hub e _, hub f _ => e == f
  | hub e _, pin f _ _ => e == f
  | pin e _ _, hub f _ => e == f
  | pin _ t _, pin _ u _ => t == u

theorem entry_correct (x y : Vertex R.toInstance) :
    R.entry x y = true ↔ near R.toInstance x y := by
  cases x <;> cases y <;> simp [entry, near]

def matrix : List (List Bool) :=
  let vs := R.enum.all
  vs.map fun x => vs.map (R.entry x)

@[simp] theorem matrix_length : R.matrix.length = 5 * n := by
  simp [matrix]

@[simp] theorem row_length (i : Nat) (hi : i < R.matrix.length) :
    R.matrix[i].length = 5 * n := by
  simp [matrix]

theorem matrix_correct (i j : Nat) (hi : i < R.enum.all.length)
    (hj : j < R.enum.all.length) :
    (R.matrix[i]'(by simpa using hi))[j]'(by simpa using hj) = true ↔
      near R.toInstance R.enum.all[i] R.enum.all[j] := by
  simp [matrix, entry_correct]

theorem matrix_size : (R.matrix.map List.length).sum = 25 * n ^ 2 := by
  simp [matrix, Function.comp_def, List.map_const', Nat.pow_two]
  rw [Nat.mul_mul_mul_comm]

end RXC3
end Astra
