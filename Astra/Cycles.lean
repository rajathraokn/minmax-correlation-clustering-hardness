import Astra.Selectors
import Astra.Gap

namespace Astra.SAT
open Cubic
variable {C V : Type} [DecidableEq C] [DecidableEq V]

private def swap (a b x : Slot C) := if x = a then b else if x = b then a else x

private theorem twice (a b x : Slot C) : swap a b (swap a b x) = x := by
  unfold swap; grind

/-- Swap the successors of a fresh slot and a previously processed slot. -/
def insertSlot (w : Wiring C) (a b : Slot C) : Wiring C where
  next i := w.next (swap a b i)
  prev i := swap a b (w.prev i)
  left i := by simp [w.left, twice]
  right i := by simp [twice, w.right]

variable (f : Slot C → V)

def cycles : List (Slot C) → Wiring C
  | [] => ⟨id,id,fun _ => rfl,fun _ => rfl⟩
  | a :: l =>
    let w := cycles l
    match l.find? (fun b => decide (f b = f a)) with
    | none => w
    | some b => insertSlot w a b

private structure Good (l : List (Slot C)) (w : Wiring C) : Prop where
  idle : ∀ i, i ∉ l → w.next i = i
  preserves : ∀ i, f (w.next i) = f i
  linked : ∀ x : Slot C → Prop, (∀ i, x i ↔ x (w.next i)) →
    ∀ i ∈ l, ∀ j ∈ l, f i = f j → (x i ↔ x j)

private theorem good (l : List (Slot C)) (nd : l.Nodup) : Good f l (cycles f l) := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, fun _ => rfl, by simp⟩
  | cons a l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    let w := cycles f l
    have old : Good f l w := ih nd
    rw [cycles]
    split
    next h =>
      have none := List.find?_eq_none.mp h
      simp only [decide_eq_true_eq] at none
      refine ⟨fun i hi => old.idle i (by simp at hi; grind),old.preserves,?_⟩
      intro x hx i hi j hj eq
      have link := old.linked x hx
      simp only [List.mem_cons] at hi hj
      grind
    next b h =>
      have hb := List.mem_of_find?_eq_some h
      have eq : f b = f a := by simpa using List.find?_some h
      have ne : b ≠ a := by grind
      change Good f (a :: l) (insertSlot w a b)
      refine ⟨?_,?_,?_⟩
      · intro i hi
        simp at hi
        simp [insertSlot, swap, hi.1, show i ≠ b by grind, old.idle i hi.2]
      · intro i
        simp [insertSlot, old.preserves, swap]
        grind
      · intro x hx i hi j hj e
        have ha := hx a
        have hb' := hx b
        simp [insertSlot, swap, ne, old.idle a fresh] at ha hb'
        have invariant (z) : x z ↔ x (w.next z) := by
          have hz := hx z
          have fixed := old.idle a fresh
          simp [insertSlot, swap] at hz
          grind
        have link := old.linked x invariant
        simp only [List.mem_cons] at hi hj
        grind

theorem cycles_iff (u : Enum (Slot C)) : Satisfiable (cycles f u.all) ↔ Exact f := by
  have g := good f u.all u.nodup
  constructor
  · rintro ⟨x,one,hx⟩
    let s (v : V) := ∃ i, f i = v ∧ x i
    have eq (i) : s (f i) ↔ x i := by
      exact ⟨fun ⟨j,h,hj⟩ => (g.linked x hx j (u.mem j) i (u.mem i) h).mp hj,
        fun hi => ⟨i,rfl,hi⟩⟩
    exact ⟨s,fun c => by simp only [eq]; exact one c⟩
  · rintro ⟨s,h⟩
    exact ⟨fun i => s (f i), h, fun i => by simp only [g.preserves]⟩

variable (F : Formula C V) (u : Enum (Slot (Clause C V)))

def build := regular (cycles (encode F) u.all)

theorem build_iff : Solvable (build F u) ↔ Sat F :=
  (regular_iff _).trans ((cycles_iff _ u).trans (encode_iff F))

theorem sat_iff_budget (vs : Enum (Vertex (build F u))) :
    Sat F ↔ ∃ P, Budget vs P 2 := by
  rw [← build_iff F u]
  constructor
  · rintro ⟨s,hs⟩
    exact ⟨partition _ s, fun x => Nat.le_of_eq (completeness vs hs x)⟩
  · exact fun ⟨_, h⟩ => soundness h

end Astra.SAT
