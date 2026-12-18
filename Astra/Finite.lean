import Astra.Cycles

namespace Astra

namespace Enum
variable {A B : Type}

def fin (n : Nat) : Enum (Fin n) :=
  ⟨List.finRange n, List.nodup_finRange n, List.mem_finRange⟩

def bool : Enum Bool := ⟨[false,true], by simp, by intro x; cases x <;> simp⟩

def product (a : Enum A) (b : Enum B) : Enum (A × B) where
  all := a.all.flatMap fun i => b.all.map fun j => (i,j)
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact b.nodup.imp (by simp)
    · apply List.Pairwise.imp _ a.nodup
      simp; grind
  mem := by rintro ⟨i,j⟩; simp [a.mem, b.mem]

def sum (a : Enum A) (b : Enum B) : Enum (A ⊕ B) where
  all := a.all.map Sum.inl ++ b.all.map Sum.inr
  nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    exact ⟨a.nodup.imp (by simp), b.nodup.imp (by simp), by simp⟩
  mem := by rintro (i|j) <;> simp [a.mem, b.mem]

@[simp] theorem product_length (a : Enum A) (b : Enum B) :
    (a.product b).all.length = a.all.length * b.all.length := by
  simp [product,List.length_flatMap,List.map_const']

@[simp] theorem sum_length (a : Enum A) (b : Enum B) :
    (a.sum b).all.length = a.all.length + b.all.length := by simp [sum]

end Enum

namespace SAT
open Cubic Enum Vertex
variable {m n : Nat} (F : Formula (Fin m) (Fin n))

def clauses (m n : Nat) : Enum (Clause (Fin m) (Fin n)) where
  all := .force :: ((fin n).all.map .opposite ++ (fin m).all.map .select ++
    ((fin m).product (fin 3)).all.map .check)
  nodup := by
    simp only [List.nodup_cons,List.nodup_append]
    refine ⟨by simp, ⟨?_, ?_, by simp⟩, ?_, by simp; grind⟩ <;>
      rw [List.nodup_iff_pairwise_ne,List.pairwise_map] <;> exact Enum.nodup _ |>.imp (by simp)
  mem := by intro c; cases c <;> simp [Enum.mem]

def slots (m n : Nat) := (clauses m n).product (fin 3)

def elements (m n : Nat) : Enum (Elements (Clause (Fin m) (Fin n))) :=
  (slots m n).sum (Enum.bool.product ((slots m n).product (fin 3)))

abbrev graph := build F (slots m n)

def block (e : Elements (Clause (Fin m) (Fin n))) : List (Vertex (graph F)) :=
  hub e false :: hub e true :: match e with
  | .inl (c,k) => [pin (.inl (c,k)) (.inl ((c,0),k)) ⟨rfl,rfl⟩,
      pin (.inl (c,k)) (.inl ((c,1),k)) ⟨rfl,rfl⟩, pin (.inl (c,k)) (.inl ((c,2),k)) ⟨rfl,rfl⟩]
  | .inr (b,o,k) =>
    let w := cycles (encode F) (slots m n).all
    [pin (.inr (b,o,k)) (.inl (group w b o k,k)) ⟨rfl,rfl⟩,
     pin (.inr (b,o,k)) (.inr (b,o,false)) ⟨rfl,rfl⟩, pin (.inr (b,o,k)) (.inr (b,o,true)) ⟨rfl,rfl⟩]

theorem pin_mem (e t) (h : (graph F).inc e t) : pin e t h ∈ block F e := by
  rcases e with ⟨c,k⟩ | ⟨b,o,k⟩ <;> rcases t with ⟨⟨d,i⟩,j⟩ | ⟨a,p,l⟩ <;>
    simp [graph,build,regular,inc] at h
  · obtain ⟨rfl,rfl⟩ := h
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [block]
  · simp [block]; grind
  · cases l <;> simp [block] <;> grind

def ownerOf : Vertex (graph F) → Elements (Clause (Fin m) (Fin n))
  | hub e _ | pin e _ _ => e

theorem block_owner (e v) (hv : v ∈ block F e) : ownerOf F v = e := by
  rcases e with ⟨c,k⟩ | ⟨b,o,k⟩ <;> simp [block] at hv <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem block_length (e) : (block F e).length = 5 := by
  rcases e with ⟨_,_⟩ | ⟨_,_,_⟩ <;> rfl

def vertices : Enum (Vertex (graph F)) where
  all := (elements m n).all.flatMap (block F)
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · rintro (⟨c,k⟩ | ⟨b,o,k⟩) _ <;> simp [block] <;> grind
    · apply List.Pairwise.imp _ (elements m n).nodup
      intro e f ne x hx y hy eq
      subst y
      exact ne ((block_owner F e x hx).symm.trans (block_owner F f x hy))
  mem := by
    intro x
    apply List.mem_flatMap.mpr
    cases x with
    | hub e i => exact ⟨e,Enum.mem _ e,by cases i <;> simp [block]⟩
    | pin e t h => exact ⟨e,Enum.mem _ e,pin_mem F e t h⟩

def output : Presentation (graph F) where
  enum := vertices F
  entry x y := match x,y with
    | hub e _, hub f _ => decide (e = f)
    | hub e _, pin f _ _ => decide (e = f)
    | pin e _ _, hub f _ => decide (e = f)
    | pin _ t _, pin _ u _ => decide (t = u)
  correct := by intro x y; cases x <;> cases y <;> simp [near]

theorem vertex_count : (output F).matrix.length = 105 * (1 + n + 4*m) := by
  rw [Presentation.matrix_length]
  change (vertices F).all.length = _
  simp [vertices, List.length_flatMap, block_length, List.map_const', elements, slots,
    clauses, fin, Enum.bool]
  omega

theorem threeSAT : Complete (output F).matrix ∧ (Sat F ↔ opt (output F).matrix ≤ 2) :=
  ⟨(output F).complete, (sat_iff_budget F (slots m n) (vertices F)).trans
    ((output F).transfer 2).symm⟩

theorem threeSAT_gap :
    (Sat F → opt (output F).matrix = 2) ∧ (¬ Sat F → opt (output F).matrix = 3) := by
  have eq := (threeSAT F).2
  constructor
  · intro h
    have hi := eq.mp h
    have lo : ¬ opt (output F).matrix ≤ 1 := by
      intro low
      obtain ⟨P,b⟩ := ((output F).transfer 1).mp low
      let e : Elements (Clause (Fin m) (Fin n)) := .inl (.force,0)
      have := hub_lower (output F).enum (P := P) (fun x => Nat.le_trans (b x) (by decide)) e
      have := b (hub e false)
      omega
    omega
  · intro h
    have lo := mt eq.mpr h
    have hi := ((output F).transfer 3).mpr ⟨_,fallback _⟩
    omega

end SAT
end Astra

