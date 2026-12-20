import DecodeAssignment
import NandPad

/-! The CNF uses the actual wire numbers. Mention every input, including
unused input ports, so the grid assignment can recover its value. -/
namespace General.Compressed.NandCode
open Cslib.Complexity Cslib.Logic.PL

def gateCNF (z : ℕ) (g : Pos) : CNF ℕ :=
  [[(z,true),(g.1,true)],[(z,true),(g.2,true)],[(z,false),(g.1,false),(g.2,false)]]

def constraints : ℕ → List Pos → CNF ℕ
  | _, [] => []
  | k, g::gs => gateCNF k g ++ constraints (k+1) gs

def mention (i : ℕ) : Clause ℕ := [(i,true),(i,false)]

def formula (c : NandCode) : CNF ℕ :=
  [(c.2.1,true)] :: ((List.range c.1).map mention ++ constraints c.1 c.2.2)

theorem mentions {c : NandCode} {i : ℕ} (hi : i < c.1) : i ∈ (formula c).vars := by
  exact List.mem_map.mpr ⟨(i,true),List.mem_flatten.mpr
    ⟨mention i,List.mem_cons.mpr (.inr (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)))),by simp [mention]⟩,rfl⟩

theorem formula_width (c : NandCode) : ∀ l ∈ formula c, l.length ≤ 3 := by
  have aux (k : ℕ) (gs : List Pos) : ∀ l ∈ constraints k gs, l.length ≤ 3 := by
    induction gs generalizing k with
    | nil => simp [constraints]
    | cons g gs ih =>
      intro l hl
      rw [constraints,List.mem_append] at hl
      rcases hl with h|h
      · simp only [gateCNF,List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> simp
      · exact ih _ _ h
  intro l hl
  rcases List.mem_cons.mp hl with rfl|h
  · simp
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    simp [mention]
  · exact aux _ _ _ h

variable (σ : ℕ → Bool)

theorem gate_iff (z : ℕ) (g : Pos) :
    (gateCNF z g).eval σ = true ↔ σ z = (!(σ g.1 && σ g.2)) := by
  unfold gateCNF CNF.eval Clause.eval Literal.eval
  simp only [List.all_cons,List.any_cons,List.all_nil,List.any_nil]
  cases σ z <;> cases σ g.1 <;> cases σ g.2 <;> decide

def Agrees (xs : Point) := ∀ j < xs.length, σ j = xs.getD j false

theorem step_iff (xs : Point) (g : Pos) (h : Agrees σ xs)
    (a : g.1 < xs.length) (b : g.2 < xs.length) :
    Agrees σ (step xs g) ↔ (gateCNF xs.length g).eval σ = true := by
  rw [gate_iff,h _ a,h _ b]
  have atEnd : (step xs g).getD xs.length false =
      (!(xs.getD g.1 false && xs.getD g.2 false)) := by
    simp [step,List.getD_eq_getElem?_getD]
  constructor
  · exact fun he => (he _ (by simp [step] : xs.length < (step xs g).length)).trans atEnd
  · intro eq i hi
    have len : (step xs g).length = xs.length+1 := by simp [step]
    by_cases lt : i < xs.length
    · simpa [step,List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using h i lt
    · rw [show i = xs.length by omega,atEnd,eq]

theorem constraints_iff (gs : List Pos) (xs : Point)
    (wf : gatesWF xs.length gs) (h : Agrees σ xs) :
    (constraints xs.length gs).eval σ = true ↔ Agrees σ (gs.foldl step xs) := by
  induction gs generalizing xs with
  | nil => simp [constraints,h]
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ha,hb,hg⟩ := wf
    have len : (step xs (a,b)).length = xs.length+1 := by simp [step]
    rw [constraints,CNF.eval_append,Bool.and_eq_true,List.foldl_cons,← step_iff σ xs _ h ha hb]
    have eq (hs : Agrees σ (step xs (a,b))) := ih _ (by rw [len]; exact hg) hs
    constructor
    · rintro ⟨hs,hc⟩
      exact (eq hs).mp (by rwa [len])
    · intro he
      have hs : Agrees σ (step xs (a,b)) := fun j hj =>
        (he j (by rw [length_foldl_step]; omega)).trans (getD_foldl_step _ gs j hj)
      exact ⟨hs,by simpa only [len] using (eq hs).mpr he⟩

theorem formula_iff {c : NandCode} (wf : WF c) (x : Cube c.1) (h : Agrees σ (List.ofFn x)) :
    (formula c).eval σ = true ↔
      output c x = true ∧ Agrees σ (c.2.2.foldl step (List.ofFn x)) := by
  have aux : CNF.eval σ ((List.range c.1).map mention) = true := by
    refine (CNF.eval_eq_true_iff _ _).mpr fun l hl => ?_
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
    simp [mention,Clause.eval,Literal.eval]
  have eq := constraints_iff σ c.2.2 (List.ofFn x) (by rw [List.length_ofFn]; exact wf.1) h
  rw [List.length_ofFn] at eq
  rw [formula,CNF.eval_cons,CNF.eval_append,aux,Bool.true_and,Bool.and_eq_true,eq]
  apply and_congr_left
  intro agree
  have ho := agree c.2.1 (by rw [length_foldl_step,List.length_ofFn]; exact wf.2)
  simp [Clause.eval,Literal.eval,ho,output]

theorem formula_forward {c : NandCode} (wf : WF c) (x : Solution c) :
    ∃ σ : ClauseField.Solution (formula c), ∀ i : Fin c.1, σ.val i = x.val i := by
  let σ := fun j => (c.2.2.foldl step (List.ofFn x.val)).getD j false
  have h : Agrees σ (List.ofFn x.val) := fun j hj => getD_foldl_step _ _ j hj
  refine ⟨⟨σ,(formula_iff σ wf x.val h).mpr ⟨x.property,fun _ _ => rfl⟩⟩,fun i => ?_⟩
  change σ i = _
  rw [h _ (by simp : i.val < (List.ofFn x.val).length)]
  simp [List.getD_eq_getElem?_getD,i.isLt]

theorem formula_backward {c : NandCode} (wf : WF c) (y : ClauseField.Solution (formula c)) :
    ∃ x : Solution c, ∀ i : Fin c.1, x.val i = y.val i := by
  let z : Cube c.1 := fun i => y.val i
  have h : Agrees y.val (List.ofFn z) := by
    intro j hj
    rw [List.length_ofFn] at hj
    simp [List.getD_eq_getElem?_getD,hj,z]
  exact ⟨⟨z,((formula_iff y.val wf z h).mp y.property).1⟩,fun _ => rfl⟩

end General.Compressed.NandCode
