import GridExtend
import Mathlib.Algebra.BigOperators.Fin

/-! Address clauses by occurrence and capacity by first occurrence.
Base-b digits give the grid coordinates even when variable names are large. -/
namespace General.Compressed.ClauseField
open Cslib.Logic.PL

structure Layout (φ : CNF ℕ) (b m : ℕ) : Prop where
  positive : 0 < b
  clauses : φ.length ≤ b^m
  capacity : φ.vars.length ≤ b^m

variable {b m : ℕ} (φ : CNF ℕ)

def entry (x : Address b m) := φ[(finFunctionFinEquiv x).val]?

def label (x : Address b m) := φ.vars[(finFunctionFinEquiv x).val]?

variable {φ} (L : Layout φ b m)

def Layout.addr (L : Layout φ b m) (x : ℕ) : Address b m :=
  if h : φ.vars.idxOf x < b^m then finFunctionFinEquiv.symm ⟨φ.vars.idxOf x,h⟩
  else fun _ => ⟨0,L.positive⟩

theorem entry_mem {x : Address b m} {c : Clause ℕ} (h : entry φ x = some c) : c ∈ φ :=
  List.mem_of_getElem? h

include L in
theorem entry_surj {c : Clause ℕ} (hc : c ∈ φ) :
    ∃ x : Address b m, entry φ x = some c := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
  refine ⟨finFunctionFinEquiv.symm ⟨i,hi.trans_le L.clauses⟩,?_⟩
  rw [entry,Equiv.apply_symm_apply]
  exact List.getElem?_eq_getElem hi

theorem Layout.retrieve (x : ℕ) (hx : x ∈ φ.vars) : label φ (L.addr x) = some x := by
  have h := List.idxOf_lt_length_of_mem hx
  rw [label,addr,dite_eq_left (h.trans_le L.capacity),Equiv.apply_symm_apply]
  exact (List.getElem?_eq_getElem h).trans (congrArg some (List.getElem_idxOf h))

variable {F : Type} [Field F]

def literalValue (h : ℕ → F) : Option (Literal ℕ) → F
  | none => 1
  | some l => h l.1 - if l.2 then 1 else 0

theorem three_terms (h : ℕ → F) (c : Clause ℕ) (hc : c.length ≤ 3) :
    ∏ j : Fin 3, literalValue h c[j.val]? = term h c := by
  match c with
  | [] | [_] | [_,_] | [_,_,_] =>
    simp [Fin.prod_univ_succ,literalValue,term]
  | _::_::_::_::_ => simp only [List.length_cons] at hc; omega

theorem term_congr {f g : ℕ → F} (h : ∀ x ∈ φ.vars, f x = g x)
    {c : Clause ℕ} (hc : c ∈ φ) : term f c = term g c := by
  unfold term
  apply congrArg List.prod
  apply List.map_congr_left
  intro l hl
  have hm : l.1 ∈ φ.vars := List.mem_map.mpr ⟨l,List.mem_flatten.mpr ⟨c,hc,hl⟩,rfl⟩
  rw [h _ hm]

end General.Compressed.ClauseField

/-! Address, activation, and sign data are public extensions on the
clause grid. Only three values of the assignment table are needed. -/
namespace General.Compressed.ClauseField
open Cslib.Logic.PL MvPolynomial Finset

def selectorDegree (B d : ℕ) := B + 3 * (B + d*B)

variable {F : Type} [Field F] {m b : ℕ} {φ : CNF ℕ} (L : Layout φ b m) (e : Fin b ↪ F)

def slot (φ : CNF ℕ) (j : Fin 3) (x : Address b m) :=
  (entry φ x).bind fun c => c[j.val]?

def coeff : Option (Literal ℕ) → F
  | none => 0
  | some _ => 1

def bias : Option (Literal ℕ) → F
  | none => 1
  | some l => -(if l.2 then 1 else 0)

noncomputable def active (φ : CNF ℕ) (m : ℕ) (e : Fin b ↪ F) : Poly F m :=
  extend e (fun x => if (entry φ x).isSome then 1 else 0)

noncomputable def Layout.whereAt (j : Fin 3) (i : Fin m) :=
  extend e (fun x : Address b m =>
    e (L.addr ((slot φ j x).getD (0,false)).1 i))

noncomputable def Layout.linear (A : Poly F m) (j : Fin 3) :=
  extend e (fun x : Address b m => coeff (slot φ j x)) * aeval (L.whereAt e j) A +
    extend e (fun x : Address b m => bias (slot φ j x))

noncomputable def Layout.selector (A : Poly F m) :=
  active φ m e * ∏ j, L.linear e A j

theorem Layout.linear_degree (A : Poly F m) {d : ℕ} (h : A.totalDegree ≤ d) (j : Fin 3) :
    (L.linear e A j).totalDegree ≤ m*b + d*(m*b) := by
  have ha (i : Fin m) : (L.whereAt e j i).totalDegree ≤ m*b := extend_degree _ _
  have sub := (totalDegree_aeval_le_mul ha A).trans (Nat.mul_le_mul_right _ h)
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact (totalDegree_mul _ _).trans (Nat.add_le_add (extend_degree _ _) sub)
  · exact (extend_degree _ _).trans (Nat.le_add_right _ _)

theorem Layout.selector_degree (A : Poly F m) {d : ℕ} (h : A.totalDegree ≤ d) :
    (L.selector e A).totalDegree ≤ selectorDegree (m*b) d := by
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (extend_degree _ _) ?_)
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun j _ => L.linear_degree e A h j)

noncomputable def Layout.assignment (A : Poly F m) (v : ℕ) :=
  eval (fun i => e (L.addr v i)) A

theorem Layout.linear_grid (A : Poly F m) (x : Address b m) (j : Fin 3) :
    eval (fun i => e (x i)) (L.linear e A j) =
      literalValue (L.assignment e A) (slot φ j x) := by
  rw [linear,map_add,map_mul,extend_at,extend_at,eval_comp]
  simp only [whereAt,extend_at]
  cases slot φ j x <;> simp [coeff,bias,literalValue,assignment,sub_eq_add_neg]

theorem Layout.selector_grid (A : Poly F m) (x : Address b m)
    (w : ∀ c ∈ φ, c.length ≤ 3) :
    eval (fun i => e (x i)) (L.selector e A) =
      ((entry φ x).map (term (L.assignment e A))).getD 0 := by
  rw [selector,map_mul,map_prod,active,extend_at]
  simp_rw [L.linear_grid]
  cases he : entry φ x with
  | none => simp
  | some c =>
    simpa [slot,he] using three_terms (L.assignment e A) c (w c (entry_mem he))

end General.Compressed.ClauseField

/-! The equation checked at one grid-space point reads exactly three
assignment values and one quotient value for each grid coordinate. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL MvPolynomial Finset

abbrev Read (m : ℕ) := Fin 3 ⊕ Fin m

variable {F : Type} [Field F] {m b : ℕ} {φ : CNF ℕ} (L : Layout φ b m) (e : Fin b ↪ F)

noncomputable def Layout.equation (_L : Layout φ b m) (e : Fin b ↪ F) (x : Fin m → F) (z : Read m → F) :=
  eval x (active φ m e) *
    ∏ j : Fin 3, (eval x (extend e (fun y : Address b m => coeff (slot φ j y))) * z (.inl j) +
      eval x (extend e (fun y : Address b m => bias (slot φ j y)))) -
    ∑ i : Fin m, eval x (factor (sides e) i) * z (.inr i)

noncomputable def Layout.replies (A : Poly F m) (Q : Fin m → Poly F m)
    (x : Fin m → F) : Read m → F
  | .inl j => eval (fun i => eval x (L.whereAt e j i)) A
  | .inr i => eval x (Q i)

theorem Layout.equation_eval (A : Poly F m) (Q : Fin m → Poly F m) (x : Fin m → F) :
    eval x (residual (sides e) (L.selector e A) Q) =
      L.equation e x (L.replies e A Q x) := by
  simp only [residual,selector,linear,map_sub,map_sum,map_mul,map_add,map_prod,
    eval_comp,equation,replies]

theorem Layout.at_clause (w : ∀ c ∈ φ, c.length ≤ 3) (A : Poly F m)
    (Q : Fin m → Poly F m) (c : Clause ℕ) (hc : c ∈ φ) :
    ∃ x, eval x (residual (sides e) (L.selector e A) Q) = term (L.assignment e A) c := by
  obtain ⟨u,hu⟩ := entry_surj L hc
  refine ⟨fun i => e (u i),?_⟩
  rw [residual_grid _ _ _ _ (sides_at e u), L.selector_grid e A u w,hu]
  rfl

theorem Layout.satisfying (h : φ ∈ ThreeSAT) :
    ∃ (A : Poly F m) (Q : Fin m → Poly F m),
      A.totalDegree ≤ m*b ∧ (∀ i, (Q i).totalDegree ≤ selectorDegree (m*b) (m*b)) ∧
        ∀ x, L.equation e x (L.replies e A Q x) = 0 := by
  obtain ⟨w,f,hf⟩ := (three_iff F φ).mp h
  let A := extend e (fun u : Address b m => f ((label φ u).getD 0))
  have agree : ∀ x ∈ φ.vars, L.assignment e A x = f x := by
    intro x hx
    simp [assignment,A,extend_at,L.retrieve x hx]
  have zero : ∀ x, (∀ i, x i ∈ sides e i) → eval x (L.selector e A) = 0 := by
    intro x hx
    obtain ⟨u,rfl⟩ := sides_cover e x hx
    rw [L.selector_grid e A u w]
    cases he : entry φ u with
    | none => rfl
    | some c =>
      have hc := entry_mem he
      exact (term_congr agree hc).trans (hf c hc)
  have nonempty (i : Fin m) : (sides e i).Nonempty :=
    ⟨_,sides_at e (fun _ : Fin m => ⟨0,L.positive⟩) i⟩
  obtain ⟨Q,hQ,hz⟩ := (grid_certificate (sides e) nonempty (L.selector e A)).mp zero
  have ha : A.totalDegree ≤ m*b := extend_degree e _
  refine ⟨A,Q,ha,fun i => (hQ i).trans (L.selector_degree e A ha),fun x => ?_⟩
  rw [← L.equation_eval,hz,map_zero]

end General.Compressed.ClauseField
