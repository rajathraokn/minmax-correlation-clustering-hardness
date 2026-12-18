import Astra.Cubic

/-! A local conversion of ordinary three-literal clauses to positive
one-in-three constraints. The two occurrences of the constant in the
first constraint are distinct slots and will be copied separately. -/
namespace Astra.SAT
open Cubic
variable {C V : Type}

/-- The Boolean sign is the value of the variable that satisfies the literal. -/
abbrev Formula (C V : Type) := Slot C → V × Bool

def Sat (F : Formula C V) : Prop :=
  ∃ x : V → Bool, ∀ c, ∃ i, x (F (c,i)).1 = (F (c,i)).2

def Exact (f : Slot C → V) : Prop :=
  ∃ s : V → Prop, ∀ c, One fun i => s (f (c,i))

inductive Var (C V : Type) where
  | zero
  | one
  | lit (v : V) (b : Bool)
  | pick (o : Slot C)
  | slack (o : Slot C)
  deriving DecidableEq

inductive Clause (C V : Type) where
  | force
  | opposite (v : V)
  | select (c : C)
  | check (o : Slot C)
  deriving DecidableEq

open Var Clause

def triple {A : Type} (x y z : A) (i : Fin 3) : A :=
  if i = 0 then x else if i = 1 then y else z

theorem one_triple {A : Type} (s : A → Prop) (x y z : A) :
    One (fun i => s (triple x y z i)) ↔
      (s x ∧ ¬ s y ∧ ¬ s z) ∨ (¬ s x ∧ s y ∧ ¬ s z) ∨ (¬ s x ∧ ¬ s y ∧ s z) := by
  constructor
  · rintro ⟨i,hi,h⟩
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    simp [triple] at *
    grind
  · rintro (h|h|h)
    · exact ⟨0,h.1,by simp [triple]; grind⟩
    · exact ⟨1,h.2.1,by simp [triple]; grind⟩
    · refine ⟨2,h.2.2,fun j hj => ?_⟩
      simp [triple] at hj
      grind

def encode (F : Formula C V) : Slot (Clause C V) → Var C V
  | (force,i) => triple zero zero one i
  | (opposite v,i) => triple (lit v false) (lit v true) zero i
  | (select c,i) => pick (c,i)
  | (check o,i) => triple (pick o) (lit (F o).1 (!(F o).2)) (slack o) i

variable (F : Formula C V)

theorem forward (h : Sat F) : Exact (encode F) := by
  obtain ⟨x,hx⟩ := h
  let chosen (c) := Classical.choose (hx c)
  let s : Var C V → Prop
    | zero => False
    | one => True
    | lit v b => x v = b
    | pick (c,i) => i = chosen c
    | slack (c,i) => i ≠ chosen c ∧ x (F (c,i)).1 = (F (c,i)).2
  refine ⟨s, ?_⟩
  rintro (_ | v | c | ⟨c,i⟩)
  · simp only [encode, one_triple]; simp [s]
  · simp only [encode, one_triple]; simp [s]
  · exact ⟨chosen c, rfl, fun _ hj => hj⟩
  · have good : x (F (c,chosen c)).1 = (F (c,chosen c)).2 := Classical.choose_spec (hx c)
    simp only [encode, one_triple]; simp [s]
    by_cases h : i = chosen c
    · subst i; simp [good]
    · cases hv : x (F (c,i)).1 <;> cases ht : (F (c,i)).2 <;> simp [h]

theorem backward (h : Exact (encode F)) : Sat F := by
  classical
  obtain ⟨s,hs⟩ := h
  have z := hs force
  simp [encode, one_triple] at z
  let x (v) := decide (s (lit v true))
  have lit_ok (v b) : s (lit v b) ↔ x v = b := by
    have hv := hs (opposite v)
    simp [encode, one_triple] at hv
    cases b <;> simp [x] <;> grind
  refine ⟨x, fun c => ?_⟩
  obtain ⟨i,hi,_⟩ := hs (select c)
  have hc := hs (check (c,i))
  change s (pick (c,i)) at hi
  simp [encode, one_triple, hi, lit_ok] at hc
  exact ⟨i, by grind⟩

theorem encode_iff : Exact (encode F) ↔ Sat F := ⟨backward F, forward F⟩

end Astra.SAT
