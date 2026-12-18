import Astra.Objective
import Astra.Encoding

/-! The transformation accepts arbitrary lists of triples. The two hubs in
a block have equal closed neighborhoods, so they share a code but occupy
distinct positions in the list and the matrix. -/
namespace Astra

abbrev Table := List (Nat × Nat × Nat)

def rawBlock (row : (Nat × Nat × Nat) × Nat) : List (Nat × Nat) :=
  let e := row.2
  [(e, 0), (e, 0), (e, row.1.1 + 1), (e, row.1.2.1 + 1), (e, row.1.2.2 + 1)]

def rawEntry (x y : Nat × Nat) : Bool :=
  if x.2 == 0 then x.1 == y.1 else if y.2 == 0 then x.1 == y.1 else x.2 == y.2

def rawMatrix (t : Table) : Matrix :=
  let vs := (t.zipIdx.map rawBlock).flatten
  vs.map fun x => vs.map (rawEntry x)

namespace RXC3

variable {n : Nat} (R : RXC3 n)

def table : Table := R.rows.toList.map fun r => (r.a.val, r.b.val, r.c.val)

@[simp] theorem table_length : R.table.length = n := by simp [table]

private def code : Vertex R.toInstance → Nat × Nat
  | .hub e _ => (e.val, 0)
  | .pin e t _ => (e.val, t.val + 1)

private theorem raw_vertices :
    (R.table.zipIdx.map rawBlock).flatten = R.enum.all.map R.code := by
  unfold enum
  rw [List.map_flatMap, List.flatMap_def]
  apply congrArg List.flatten
  apply List.ext_getElem (by simp)
  intro i hi hj
  simp [List.getElem_zipIdx, table, rawBlock, block, code]

private theorem raw_entry (x y : Vertex R.toInstance) :
    rawEntry (R.code x) (R.code y) = R.entry x y := by
  cases x <;> cases y <;> simp [rawEntry, code, entry] <;> rfl

theorem raw_eq : rawMatrix R.table = R.matrix := by
  simp [rawMatrix, raw_vertices, matrix, Function.comp_def, raw_entry]

end RXC3
end Astra
