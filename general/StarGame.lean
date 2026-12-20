import StarBound

/-! A projection graph before reversing the incidence relation. Each center
has one neighbor array, shared by every requested index that reaches it.
The optional projection may reject regardless of the right label. -/
namespace General.Compressed

structure StarGame (m : ℕ) where
  coins : ℕ
  reads : ℕ
  positive : 0 < reads
  bits : ℕ
  height : ℕ
  center : Pos → ℕ → ℕ
  neighbor : ℕ → ℕ → ℕ → ℕ
  project : ℕ → ℕ → ℕ → Cube bits → Option (Cube height)
  value : Pos → ℕ → ℕ → Cube bits → Option (Cube m)

namespace StarGame
variable {m : ℕ} (G : StarGame m)

def query (p : Pos) (r s : ℕ) := G.neighbor p.1 (G.center p r) s

def projection (p : Pos) (r s : ℕ) := G.project p.1 (G.center p r) s

def output (p : Pos) (r s : ℕ) (x : Cube G.bits) : Option (Cube m) :=
  (G.projection p r s x).bind fun _ => G.value p r s x

theorem output_iff (p : Pos) (r s : ℕ) (x : Cube G.bits) (a : Cube m) :
    G.output p r s x = some a ↔
      (G.projection p r s x).isSome ∧ G.value p r s x = some a := by
  unfold output
  cases G.projection p r s x <;> simp

/-- Each check sees just the first label, one other label and a proposed
output. Rejection by any projection or decoding predicate is fatal. -/
def test (p : Pos) (r s : ℕ) (x y : Cube G.bits) (a : Cube m) : Bool :=
  decide (G.projection p r s y = G.projection p r 0 x ∧ G.output p r s y = some a)

def decode (p : Pos) (r : ℕ) (l : ℕ → Cube G.bits) : Option (Cube m) :=
  (G.output p r 0 (l 0)).filter fun a =>
    (List.range G.reads).all fun s => G.test p r s (l 0) (l s) a

theorem decode_iff (p : Pos) (r : ℕ) (l : ℕ → Cube G.bits) (a : Cube m) :
    G.decode p r l = some a ↔
      ∀ s < G.reads, G.projection p r s (l s) = G.projection p r 0 (l 0) ∧
        G.output p r s (l s) = some a := by
  simp only [decode, Option.filter_eq_some_iff, List.all_eq_true, List.mem_range, test,
    decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨(h 0 G.positive).2,h⟩⟩

theorem decode_test (p : Pos) (r : ℕ) (l : ℕ → Cube G.bits) (a : Cube m) :
    ((List.range G.reads).all fun s => G.test p r s (l 0) (l s) a) =
      decide (G.decode p r l = some a) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, test, decide_eq_true_eq, decode_iff]

end StarGame
end General.Compressed
