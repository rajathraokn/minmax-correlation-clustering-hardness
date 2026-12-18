import Astra.Instance

/-! Regularize a positive one-in-three instance. Each occurrence has three
copies. Two ways to group the copies into triples enforce consistency.
Only the copy with index zero moves in the second grouping. -/
namespace Astra.Cubic

abbrev Slot (C : Type) := C × Fin 3

structure Wiring (C : Type) where
  next : Slot C → Slot C
  prev : Slot C → Slot C
  left : ∀ i, prev (next i) = i
  right : ∀ i, next (prev i) = i

variable {C : Type} (w : Wiring C)

def One (p : Fin 3 → Prop) : Prop := ∃ i, p i ∧ ∀ j, p j → j = i

/-- Each clause has one true slot. Slots on the same variable cycle agree. -/
def Satisfiable : Prop :=
  ∃ x : Slot C → Prop, (∀ c, One fun i => x (c,i)) ∧ ∀ o, x o ↔ x (w.next o)

abbrev Elements (C : Type) := (C × Fin 3) ⊕ (Bool × Slot C × Fin 3)
abbrev Sets (C : Type) := (Slot C × Fin 3) ⊕ (Bool × Slot C × Bool)

def group (b : Bool) (o : Slot C) (k : Fin 3) :=
  if b && k == 0 then w.next o else o

def owner (b : Bool) (o : Slot C) (k : Fin 3) :=
  if b && k == 0 then w.prev o else o

theorem group_iff (b : Bool) (o p : Slot C) (k : Fin 3) :
    group w b o k = p ↔ o = owner w b p k := by
  unfold group owner
  split
  · exact ⟨fun h => by rw [← h, w.left], fun h => by rw [h, w.right]⟩
  · rfl

def inc : Elements C → Sets C → Prop
  | .inl (c,k), .inl ((d,_),j) => c = d ∧ k = j
  | .inl _, .inr _ => False
  | .inr (b,o,k), .inl (p,j) => group w b o k = p ∧ k = j
  | .inr (b,o,_), .inr (a,p,_) => b = a ∧ o = p

private theorem three_idx (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem rows (e : Elements C) : Three (inc w e) := by
  rcases e with ⟨c,k⟩ | ⟨b,o,k⟩
  · refine ⟨.inl ((c,0),k), .inl ((c,1),k), .inl ((c,2),k), by simp, by simp, by simp, ?_⟩
    rintro (⟨⟨d,i⟩,j⟩ | ⟨a,p,l⟩)
    · have := three_idx i; simp [inc]; grind
    · simp [inc]
  · refine ⟨.inl (group w b o k,k), .inr (b,o,false), .inr (b,o,true),
      by simp, by simp, by simp, ?_⟩
    rintro (⟨p,j⟩ | ⟨a,p,l⟩)
    · simp [inc]; grind
    · cases l <;> simp [inc] <;> grind

theorem cols (t : Sets C) : Three (fun e => inc w e t) := by
  rcases t with ⟨⟨c,i⟩,k⟩ | ⟨b,o,l⟩
  · refine ⟨.inl (c,k), .inr (false,owner w false (c,i) k,k),
      .inr (true,owner w true (c,i) k,k), by simp, by simp, by simp, ?_⟩
    rintro (⟨d,j⟩ | ⟨a,p,j⟩)
    · simp [inc]
    · cases a <;> simp [inc, group_iff] <;> grind
  · refine ⟨.inr (b,o,0), .inr (b,o,1), .inr (b,o,2), by simp, by simp, by simp, ?_⟩
    rintro (⟨d,j⟩ | ⟨a,p,j⟩)
    · simp [inc]
    · have := three_idx j; simp [inc]; grind

def regular : Instance (Elements C) (Sets C) := ⟨inc w, rows w, cols w⟩

def extend (x : Slot C → Prop) : Sets C → Prop
  | .inl (o,_) => x o
  | .inr (_,o,l) => ¬ x o ∧ l = false

theorem forward (h : Satisfiable w) : Solvable (regular w) := by
  obtain ⟨x,one,same⟩ := h
  refine ⟨extend x, ?_⟩
  change ∀ e, ∃ t, inc w e t ∧ extend x t ∧ ∀ r, inc w e r → extend x r → r = t
  rintro (⟨c,k⟩ | ⟨b,o,k⟩)
  · obtain ⟨i,hi,uniq⟩ := one c
    refine ⟨.inl ((c,i),k), ⟨rfl,rfl⟩, hi, ?_⟩
    rintro (⟨⟨d,j⟩,l⟩ | ⟨a,p,l⟩) <;> simp [inc, extend] <;> grind
  · have eq : x (group w b o k) ↔ x o := by
      unfold group; split
      · exact (same o).symm
      · rfl
    by_cases ho : x o
    · refine ⟨.inl (group w b o k,k), ⟨rfl,rfl⟩, eq.mpr ho, ?_⟩
      rintro (⟨p,j⟩ | ⟨a,p,l⟩) <;> simp [inc, extend] <;> grind
    · refine ⟨.inr (b,o,false), ⟨rfl,rfl⟩, ⟨ho,rfl⟩, ?_⟩
      rintro (⟨p,j⟩ | ⟨a,p,l⟩) <;> simp [inc, extend] <;> grind

/-- All three constraints share the same two auxiliary variables. -/
theorem shared {s} (hs : Cover (regular w) s) (b : Bool) (o : Slot C) (k : Fin 3) :
    s (.inl (group w b o k,k)) ↔ ∀ l, ¬ s (.inr (b,o,l)) := by
  obtain ⟨t,ht,st,uniq⟩ := hs (.inr (b,o,k))
  have hi : (regular w).inc (.inr (b,o,k)) (.inl (group w b o k,k)) := ⟨rfl,rfl⟩
  constructor
  · intro h l hl
    have := (uniq _ hi h).trans (uniq (.inr (b,o,l)) ⟨rfl,rfl⟩ hl).symm
    contradiction
  · intro none
    rcases t with ⟨p,j⟩ | ⟨a,p,l⟩ <;> simp [regular, inc] at ht <;> grind

theorem backward (h : Solvable (regular w)) : Satisfiable w := by
  obtain ⟨s,hs⟩ := h
  refine ⟨fun o => s (.inl (o,0)), ?_, ?_⟩
  · intro c
    obtain ⟨t,ht,st,uniq⟩ := hs (.inl (c,0))
    rcases t with ⟨⟨d,i⟩,k⟩ | ⟨a,p,l⟩
    · change c = d ∧ (0 : Fin 3) = k at ht
      obtain ⟨rfl,rfl⟩ := ht
      refine ⟨i,st,fun j hj => ?_⟩
      simpa using uniq (.inl ((c,j),0)) ⟨rfl,rfl⟩ hj
    · exact False.elim ht
  · intro o
    have a := (shared w hs false o 0).trans (shared w hs false o 1).symm
    have b := (shared w hs true o 1).trans (shared w hs true o 0).symm
    exact a.trans b

theorem regular_iff : Solvable (regular w) ↔ Satisfiable w := ⟨backward w, forward w⟩

end Astra.Cubic
