import Std

/-! Restricted exact cover by 3-sets and its complete signed graph. -/
namespace Astra

variable {E T V : Type}

def Three (p : V → Prop) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, p x ↔ x = a ∨ x = b ∨ x = c

theorem Three.at_mem {p : V → Prop} (hp : Three p) {a} (ha : p a) :
    ∃ b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x, p x ↔ x = a ∨ x = b ∨ x = c := by
  obtain ⟨x, y, z, _, _, _, h⟩ := hp
  rcases (h a).mp ha with rfl | rfl | rfl
  · exact ⟨y, z, by grind⟩
  · exact ⟨x, z, by grind⟩
  · exact ⟨x, y, by grind⟩

structure Instance (E T : Type) where
  inc : E → T → Prop
  row : ∀ e, Three (inc e)
  col : ∀ t, Three (fun e => inc e t)

variable (I : Instance E T)

def Cover (s : T → Prop) : Prop :=
  ∀ e, ∃ t, I.inc e t ∧ s t ∧ ∀ r, I.inc e r → s r → r = t

def Solvable : Prop := ∃ s, Cover I s

inductive Vertex where
  | hub (e : E) (b : Bool)
  | pin (e : E) (t : T) (h : I.inc e t)
  deriving DecidableEq

open Vertex

/-- Closed positive neighborhood. Off the diagonal, false means negative. -/
def near : Vertex I → Vertex I → Prop
  | hub e _, hub f _ => e = f
  | hub e _, pin f _ _ => e = f
  | pin e _ _, hub f _ => e = f
  | pin _ t _, pin _ u _ => t = u

theorem near_self (x : Vertex I) : near I x x := by cases x <;> exact rfl

theorem near_symm (x y : Vertex I) : near I x y ↔ near I y x := by
  cases x <;> cases y <;> exact eq_comm

structure Enum (V : Type) where
  all : List V
  nodup : all.Nodup
  mem : ∀ x, x ∈ all

end Astra
