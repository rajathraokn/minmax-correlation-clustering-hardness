import Astra.Geometry

namespace Astra
open Vertex
variable {E T : Type} {I : Instance E T}

/-- The diagonal contributes zero because both relations are reflexive. -/
noncomputable def error (u : Enum (Vertex I)) (P : Setoid (Vertex I)) (x : Vertex I) : Nat :=
  count u.all (Diff (near I x) (P.r x))

def Budget (u : Enum (Vertex I)) (P : Setoid (Vertex I)) (k : Nat) : Prop :=
  ∀ x, error u P x ≤ k

variable {u : Enum (Vertex I)} {P : Setoid (Vertex I)}

theorem same_block {x y : Vertex I} (h : P.r x y) : P.r x = P.r y :=
  funext fun _ => propext ⟨P.iseqv.trans (P.iseqv.symm h), P.iseqv.trans h⟩

theorem Budget.clique (b : Budget u P 2) {x y} (h : P.r x y) : near I x y := by
  have hy := b y
  unfold error at hy
  rw [← same_block h] at hy
  have lb := close_overlap u.all _ _ _ (degree u x) (degree u y) (b x) hy
  apply Classical.byContradiction
  intro hn
  have := few_common u x y hn
  omega

theorem Budget.large (b : Budget u P 2) (x) : 3 ≤ count u.all (P.r x) := by
  have := count_le_diff u.all (near I x) (P.r x)
  rw [degree] at this
  have h := b x
  unfold error at h
  omega

theorem Budget.third (b : Budget u P 2) (x y z : Vertex I) :
    ∃ w, P.r x w ∧ w ≠ y ∧ w ≠ z := by
  apply Classical.byContradiction
  intro hn
  have le := u.upper (P.r x) [y,z] (by simp; grind)
  have := b.large x
  simp at le
  omega

/-- A pin outside its element's first hub must take its entire set triangle. -/
theorem Budget.set_triangle (b : Budget u P 2) {e t} (h : I.inc e t)
    (out : ¬ P.r (pin e t h) (hub e false)) (f) (hf : I.inc f t) :
    P.r (pin e t h) (pin f t hf) := by
  let x := pin e t h
  have noHub (a i) (ha : P.r x (hub a i)) : False := by
    have ea : e = a := b.clique ha
    subst a
    obtain ⟨w, hw, hx, ht⟩ := b.third x x (hub e true)
    have h1 := b.clique hw
    have h2 := b.clique (P.iseqv.trans (P.iseqv.symm ha) hw)
    cases w with
    | hub g j => cases j <;> simp [near, x] at * <;> grind
    | pin g s _ => simp [near, x] at *; grind
  by_cases ef : e = f
  · subst f; exact P.iseqv.refl _
  obtain ⟨a,c,_,_,_,hc⟩ := (I.col t).at_mem h
  have hf' := (hc f).mp hf
  have get (g : E) (hg : I.inc g t) (fg : f ≠ g) (eg : e ≠ g) : P.r x (pin f t hf) := by
    obtain ⟨v,hv,hv1,hv2⟩ := b.third x x (pin g t hg)
    have h1 := b.clique hv
    cases v with
    | hub j k => exact (noHub j k hv).elim
    | pin j r hj =>
      change t = r at h1
      subst r
      have := (hc j).mp hj
      have hgc := (hc g).mp hg
      simp [x] at hv1 hv2 hv ⊢
      grind
  by_cases fa : f = a
  · exact get c ((hc c).mpr (by simp)) (by grind) (by grind)
  · exact get a ((hc a).mpr (by simp)) fa (by grind)

def chosen (P : Setoid (Vertex I)) (t : T) : Prop :=
  ∀ e (he : I.inc e t), P.r (pin e t he) (hub e false)

theorem Budget.propagate (b : Budget u P 2) {e t} {h : I.inc e t}
    (hit : P.r (pin e t h) (hub e false)) : chosen P t := by
  intro f hf
  apply Classical.byContradiction
  intro out
  have same := b.set_triangle hf out e h
  have fe : f = e := b.clique (P.iseqv.trans same hit)
  subst f
  exact out hit

theorem soundness (b : Budget u P 2) : Solvable I := by
  refine ⟨chosen P, fun e => ?_⟩
  obtain ⟨w, hw, hw0, hw1⟩ := b.third (hub e false) (hub e false) (hub e true)
  have ew := b.clique hw
  cases w with
  | hub f j => cases j <;> simp [near] at * <;> grind
  | pin f t h =>
    change e = f at ew
    subst f
    refine ⟨t, h, b.propagate (P.iseqv.symm hw), ?_⟩
    intro r hr sr
    exact b.clique (P.iseqv.trans (sr e hr) hw)

end Astra
