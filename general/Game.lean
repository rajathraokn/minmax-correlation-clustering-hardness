import Decode
import Yes
import Sound
import Mathlib.Data.Fintype.Sum

namespace General
open Cslib.Complexity Cslib.PCP.Encoded
noncomputable section

variable {α β γ : Type} {R : ℕ}

abbrev Trial (α : Type) (R : ℕ) :=
  {z : (α → Bool) × (Fin (R+1) → α → Bool) //
    ∀ i j, i ≠ j → ∀ a, z.2 i a ≠ z.1 a → z.2 j a = z.1 a}

def all (α : Type) [Finite α] : List α := (Fintype.ofFinite α).elems.toList

@[simp] theorem mem_all [Finite α] (x : α) : x ∈ all α := by
  let _ := Fintype.ofFinite α
  exact Finset.mem_toList.mpr (Finset.mem_univ _)

def pins (k : (α → Bool) → ℕ) (u : ℕ) : Eqns :=
  (all Bool).map fun b => (key (u,k (fun _ => b)), .inl b)

def tests (R : ℕ) [Finite α] (k : (α → Bool) → ℕ) (u : ℕ) : List (Test R) :=
  (all (Trial α R)).map fun z => ((u,k z.val.1),fun i => (u,k (z.val.2 i)))

def Strong (f : Hub → Bool) (t : Test R) :=
  ∀ i j, i ≠ j → f (key (t.2 i)) ≠ f (key t.1) → f (key (t.2 j)) = f (key t.1)

theorem dictator [Finite α] {f : Hub → Bool} {k : (α → Bool) → ℕ} {u : ℕ}
    (a : α) (h : ∀ x, f (key (u,k x)) = x a) :
    ∀ t ∈ tests R k u, Strong f t := by
  intro t ht
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp ht
  intro i j hij
  simp only [h]
  exact z.property i j hij a

variable [Fintype β] [Fintype γ]
abbrev Labels (β γ : Type) := (β → Bool) ⊕ (γ → Bool)

def label (a : Labels β γ) := (Finite.equivFin (Labels β γ) a).val

theorem label_inj : Function.Injective (label (β := β) (γ := γ)) :=
  Fin.val_injective.comp (Finite.equivFin _).injective

def left (γ : Type) [Fintype γ] (x : β → Bool) := label (γ := γ) (.inl x)
def right (β : Type) [Fintype β] (y : γ → Bool) := label (β := β) (.inr y)

abbrev LC (β γ : Type) := Cslib.PCP.Encoded.Graph (β → γ)
abbrev Arc (β γ : Type) := Cslib.PCP.Encoded.Edge (β → γ)

def equations (e : Arc β γ) : Eqns :=
  pins (left (β := β) γ) e.src ++ pins (right (γ := γ) β) e.dst ++
    (all (γ → Bool)).map fun x =>
      (key (e.src,left γ (x ∘ e.constraint)), key (e.dst,right β x))

def checks (R : ℕ) (e : Arc β γ) : List (Test R) :=
  tests R (left (β := β) γ) e.src ++ tests R (right (γ := γ) β) e.dst

def reduce (R : ℕ) (G : LC β γ) : Signed :=
  compile R (G.edges.flatMap equations) (G.edges.flatMap (checks R))

def assignment (l : ℕ → β) (r : ℕ → γ) : Hub → Bool :=
  Sum.elim id (Sum.elim (fun _ => false) fun w =>
    Function.extend (label (β := β) (γ := γ)) (Sum.elim (fun x => x (l w.1)) (fun y => y (r w.1)))
      (fun _ => false) w.2)

@[simp] theorem assignedL (l : ℕ → β) (r : ℕ → γ) (u : ℕ) (x : β → Bool) :
    assignment l r (key (u,left γ x)) = x (l u) := by
  simp [assignment,key,left,label_inj.extend_apply]

@[simp] theorem assignedR (l : ℕ → β) (r : ℕ → γ) (u : ℕ) (x : γ → Bool) :
    assignment l r (key (u,right β x)) = x (r u) := by
  simp [assignment,key,right,label_inj.extend_apply]

theorem complete (G : LC β γ) (l : ℕ → β) (r : ℕ → γ)
    (sat : ∀ e ∈ G.edges, e.constraint (l e.src) = r e.dst) :
    Exact (reduce R G) 1 := by
  refine ⟨⟨paint (assignment l r),yes _ (fun _ => rfl) (fun _ => rfl) ?_ ?_⟩,?_⟩
  · intro a b hab
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hab
    simp only [equations,pins,List.mem_append,List.mem_map] at h
    rcases h with (⟨x,_,hx⟩|⟨x,_,hx⟩)|⟨x,_,hx⟩ <;>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hx
    · exact assignedL _ _ _ _
    · exact assignedR _ _ _ _
    · simp [sat e he]
  · intro t ht
    obtain ⟨e,_,h⟩ := List.mem_flatMap.mp ht
    rcases List.mem_append.mp h with h|h
    · exact dictator (l e.src) (assignedL l r e.src) t h
    · exact dictator (r e.dst) (assignedR l r e.dst) t h
  · intro j hj p
    have : j = 0 := by omega
    subst j
    exact nonzero p

/-- Isolated vertices have no tests. Fill only those holes with a dictator. -/
theorem fill [Finite α] [Nonempty α] (k : (α → Bool) → ℕ) (f : Hub → Bool)
    (u : ℕ) (hp : ∀ b, f (.inl b) = b) (hr : 0 < R) :
    ∃ h : (α → Bool) → Bool, Star R h ∧ (∀ b, h (fun _ => b) = b) ∧
      ((∀ a b, (a,b) ∈ pins k u → f a = f b) →
      (∀ t ∈ tests R k u, ∃ i, f (key (t.2 i)) = f (key t.1)) →
      ∀ x, h x = f (key (u,k x))) := by
  classical
  let g (x : α → Bool) := f (key (u,k x))
  have ok (h : ∀ a b, (a,b) ∈ pins k u → f a = f b)
      (w : ∀ t ∈ tests R k u, ∃ i, f (key (t.2 i)) = f (key t.1)) :
      Star R g ∧ ∀ b, g (fun _ => b) = b := by
    constructor
    · intro x y disj
      exact w _ (List.mem_map.mpr ⟨⟨(x,y),disj⟩,mem_all _,rfl⟩)
    · intro b
      exact (h _ _ (List.mem_map.mpr ⟨b,mem_all _,rfl⟩)).trans (hp b)
  by_cases good : Star R g ∧ ∀ b, g (fun _ => b) = b
  · exact ⟨g,good.1,good.2,fun _ _ _ => rfl⟩
  let a := Classical.arbitrary α
  refine ⟨fun x => x a,?_,fun _ => rfl,fun h w => (good (ok h w)).elim⟩
  intro x y disj
  by_cases eq : y 0 a = x a
  · exact ⟨0,eq⟩
  ·
    exact ⟨⟨1,by omega⟩,disj 0 ⟨1,by omega⟩ (by simp) a eq⟩

variable [DecidableEq β] [DecidableEq γ] [Nonempty β] [Nonempty γ]

theorem sound (hr : 0 < R) (G : LC β γ)
    (low : 1 - (G.toGraph projectionEval).unsatVal < 1 / ((R : ℝ) * R * (R * R))) :
    Exact (reduce R G) (R+1) := by
  refine ⟨⟨_,upper⟩,?_⟩
  intro j hj p hp
  obtain ⟨f,pinF,eqF,weak⟩ := extract (hp.mono (show j ≤ R by omega))
  choose l hl pl el using fun u => fill (left (β := β) γ) f u pinF hr
  choose r hr' pr er using fun v => fill (right (γ := γ) β) f v pinF hr
  apply low.not_ge
  apply decode hr G l r hl hr' pl pr
  intro e he x
  have eq (a b) (hab : (a,b) ∈ equations e) :=
    eqF a b (List.mem_flatMap.mpr ⟨e,he,hab⟩)
  have w (t) (ht : t ∈ checks R e) := weak t (List.mem_flatMap.mpr ⟨e,he,ht⟩)
  rw [el e.src (fun a b h => eq a b (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))))
        (fun t h => w t (List.mem_append.mpr (.inl h))),
      er e.dst (fun a b h => eq a b (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))))
        (fun t h => w t (List.mem_append.mpr (.inr h)))]
  exact eq _ _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨x,mem_all _,rfl⟩)))

end
end General
