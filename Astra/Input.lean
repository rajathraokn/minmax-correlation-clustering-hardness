import Astra.Finite
import Astra.Padding

namespace Astra.SAT

abbrev Input (m n : Nat) := Vector (Vector (Fin n × Bool) 3) m

variable {m n : Nat}

def asFormula (t : Input m n) : Formula (Fin m) (Fin n) :=
  fun p => t[p.1.val][p.2.val]

def tabulate (F : Formula (Fin m) (Fin n)) : Input m n :=
  Vector.ofFn fun c => Vector.ofFn fun i => F (c,i)

theorem tabulate_formula (F : Formula (Fin m) (Fin n)) :
    asFormula (tabulate F) = F := by
  funext p
  simp [asFormula, tabulate]

theorem formula_tabulate (t : Input m n) : tabulate (asFormula t) = t := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [tabulate,asFormula]

def Accepts (t : Input m n) : Prop :=
  ∃ x : Fin n → Bool, ∀ c ∈ t, ∃ l ∈ c, x l.1 = l.2

theorem accepts_iff (t : Input m n) : Accepts t ↔ Sat (asFormula t) := by
  constructor
  · rintro ⟨x,h⟩
    refine ⟨x, fun c => ?_⟩
    obtain ⟨l,hl,e⟩ := h _ (Vector.getElem_mem c.isLt)
    obtain ⟨j,hj,rfl⟩ := Vector.getElem_of_mem hl
    exact ⟨⟨j,hj⟩,e⟩
  · rintro ⟨x,h⟩
    refine ⟨x, fun c hc => ?_⟩
    obtain ⟨i,hi,rfl⟩ := Vector.getElem_of_mem hc
    obtain ⟨j,e⟩ := h ⟨i,hi⟩
    exact ⟨_, Vector.getElem_mem j.isLt,e⟩

def reduce (t : Input m n) : Matrix := (output (asFormula t)).matrix

theorem input_gap (t : Input m n) : Complete (reduce t) ∧
    (reduce t).length = 105 * (1 + n + 4*m) ∧
    (Accepts t → opt (reduce t) = 2) ∧ (¬ Accepts t → opt (reduce t) = 3) := by
  rw [accepts_iff]
  exact ⟨(threeSAT _).1, vertex_count _, threeSAT_gap _⟩

/-- On bounded variable indices this gives the width-at-most-three syntax
an explicit path to the exact-width vector input. -/
abbrev Lit (n : Nat) := Fin n × Bool
abbrev Tri (n : Nat) := Lit n × Lit n × Lit n

def triples (ts : List (Tri n)) : Input ts.length n :=
  Vector.ofFn fun i => #v[ts[i.val].1, ts[i.val].2.1, ts[i.val].2.2]

theorem triples_accept (ts : List (Tri n)) :
    Accepts (triples ts) ↔ ∃ x : Fin n → Bool, ∀ t ∈ ts,
      (toList3 t).any (fun l => x l.1 == l.2) = true := by
  unfold Accepts
  apply exists_congr
  intro x
  constructor
  · intro h t ht
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ht
    obtain ⟨l,hl,eq⟩ := h _ (Vector.getElem_mem (show i < ts.length from hi))
    apply List.any_eq_true.mpr
    exact ⟨l, by simpa [triples,toList3] using hl, beq_iff_eq.mpr eq⟩
  · intro h c hc
    obtain ⟨i,hi,rfl⟩ := Vector.getElem_of_mem hc
    obtain ⟨l,hl,eq⟩ := List.any_eq_true.mp (h _ (List.getElem_mem hi))
    exact ⟨l, by simpa [triples,toList3] using hl, beq_iff_eq.mp eq⟩

def WidthThree (cs : List (List (Lit n))) : Prop :=
  ∃ x : Fin n → Bool, ∀ c ∈ cs, c.length ≤ 3 ∧ c.any (fun l => x l.1 == l.2) = true

theorem widthThree_iff (cs : List (List (Lit n))) :
    WidthThree cs ↔ ∃ ts, cs.mapM pad3 = some ts ∧ Accepts (triples ts) := by
  unfold WidthThree
  simp only [← pad_formula, triples_accept]
  constructor
  · rintro ⟨x,ts,h,good⟩
    exact ⟨ts,h,x,good⟩
  · rintro ⟨ts,h,x,good⟩
    exact ⟨x,ts,h,good⟩

/-- A fixed contradiction for malformed formulas and empty clauses. -/
def reject : Input 2 1 := #v[#v[(0,true),(0,true),(0,true)],#v[(0,false),(0,false),(0,false)]]

theorem reject_no : ¬ Accepts reject := by
  rw [accepts_iff]
  rintro ⟨x,h⟩
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  have pos : ∀ i : Fin 3, asFormula reject (0,i) = (0,true) := by decide
  have neg : ∀ j : Fin 3, asFormula reject (1,j) = (0,false) := by decide
  rw [pos i] at hi
  rw [neg j] at hj
  simp at hi hj; grind

def widthReduce (cs : List (List (Lit n))) : Matrix :=
  match cs.mapM pad3 with
  | none => reduce reject
  | some ts => reduce (triples ts)

theorem width_gap (cs : List (List (Lit n))) :
    Complete (widthReduce cs) ∧ (WidthThree cs → opt (widthReduce cs) = 2) ∧
      (¬ WidthThree cs → opt (widthReduce cs) = 3) := by
  rw [widthThree_iff]
  unfold widthReduce
  cases h : cs.mapM pad3 with
  | none =>
    have r := input_gap reject
    simp [r.1, r.2.2.2 reject_no]
  | some ts =>
    have r := input_gap (triples ts)
    simpa using And.intro r.1 r.2.2

end Astra.SAT
