import Packing

namespace General.Compressed

abbrev Cube (m : ℕ) := Fin m → Bool
variable {m b : ℕ}

theorem cube_card (m : ℕ) : Fintype.card (Cube m) = 2^m := by
  simp [Cube]

/-- Pair (0,x) with (1,x XOR t). Only shifts with first bit one
are needed, so every smaller alphabet has a canonical representation. -/
def mate (t : Cube m) (x : Cube (m+1)) : Cube (m+1) :=
  Fin.cons (!x 0) (fun i => x i.succ ^^ t i)

def fold (t : Cube m) (x : Cube (m+1)) : Cube m :=
  fun i => x i.succ ^^ (x 0 && t i)

def diff (x y : Cube (m+1)) : Cube m := fun i => x i.succ ^^ y i.succ

theorem fiber (t : Cube m) (x y : Cube (m+1)) :
    fold t x = fold t y ↔ y = x ∨ y = mate t x := by
  constructor
  · intro h
    by_cases h0 : y 0 = x 0
    · left
      funext i
      cases i using Fin.cases with
      | zero => exact h0
      | succ i =>
        have hi := congrFun h i
        simp only [fold,h0] at hi
        cases e : (x 0 && t i) <;> simp [e] at hi <;> exact hi.symm
    · right
      funext i
      cases i using Fin.cases with
      | zero => simpa [mate] using Bool.eq_not_of_ne h0
      | succ i =>
        have hi := congrFun h i
        simp only [mate,Fin.cons_succ]
        cases hx : x 0 <;> cases ht : t i <;>
          simp [fold,hx,ht,Bool.eq_not_of_ne h0] at hi ⊢ <;> simp [hi]
  · rintro (rfl|rfl)
    · rfl
    funext i
    cases hx : x 0 <;> cases ht : t i <;> simp [fold,mate,hx,ht]

variable (S H : Finset (Cube (m+1))) (t : Cube m)

def moved := S.image (mate t)
def forbid := (S ×ˢ H).image (fun p => diff p.1 p.2)

theorem forbid_card : (forbid S H).card ≤ S.card * H.card :=
  Finset.card_image_le.trans (Finset.card_product _ _).le

theorem clear (ht : t ∉ forbid S H) : Disjoint (moved S t) H := by
  apply Finset.disjoint_left.mpr
  intro y hy h
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  apply ht
  apply Finset.mem_image.mpr
  refine ⟨(x,mate t x),Finset.mem_product.mpr ⟨hx,h⟩,?_⟩
  funext i
  simp [diff,mate]

def pull {α β : Type} [Fintype α] [DecidableEq β] (q : α → β) (Y : Finset β) : Finset α := by
  exact Finset.univ.filter (fun x => q x ∈ Y)

@[simp] theorem mem_pull {α β : Type} [Fintype α] [DecidableEq β] {q : α → β} {Y : Finset β} {x : α} :
    x ∈ pull q Y ↔ q x ∈ Y := by classical simp [pull]

@[simp] theorem pull_empty {α β : Type} [Fintype α] [DecidableEq β] (q : α → β) :
    pull q ∅ = ∅ := by ext; simp

theorem pull_image : pull (fold t) (S.image (fold t)) = S ∪ moved S t := by
  ext y
  simp only [mem_pull, Finset.mem_image, fiber, Finset.mem_union, moved]
  grind

theorem disjoint_fold (dis : Disjoint S H) (ht : t ∉ forbid S H) :
    Disjoint (S.image (fold t)) (H.image (fold t)) := by
  apply Finset.disjoint_left.mpr
  intro _ hx hy
  obtain ⟨x,hs,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y,hh,eq⟩ := Finset.mem_image.mp hy
  rcases (fiber t x y).mp eq.symm with rfl|rfl
  · exact Finset.disjoint_left.mp dis hs hh
  exact Finset.disjoint_left.mp (clear S H t ht) (Finset.mem_image_of_mem _ hs) hh

end General.Compressed
