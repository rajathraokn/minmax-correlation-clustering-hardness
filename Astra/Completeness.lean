import Astra.Soundness

namespace Astra
open Vertex
variable {E T : Type} {I : Instance E T}

/-- Selected pins join their two hubs. All other pins stay with their set. -/
noncomputable def label (s : T → Prop) : Vertex I → E ⊕ T := by
  classical
  exact fun v => match v with
    | hub e _ => .inl e
    | pin e t _ => if s t then .inl e else .inr t

noncomputable def partition (I : Instance E T) (s : T → Prop) : Setoid (Vertex I) :=
  ⟨fun x y => label s x = label s y, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩

variable (u : Enum (Vertex I)) {s : T → Prop}

theorem inside (hs : Cover I s) (x y : Vertex I) (h : (partition I s).r x y) : near I x y := by
  change label s x = label s y at h
  match x, y with
  | hub _ _, hub _ _ => simpa [label, near] using h
  | hub _ _, pin _ _ _ | pin _ _ _, hub _ _ =>
    simp [label] at h; split at h <;> simp [near] at * <;> grind
  | pin e t ht, pin f r hr =>
    obtain ⟨a, _, _, uniq⟩ := hs e
    simp [label] at h
    split at h <;> split at h <;> simp [near] at * <;> grind

theorem hub_size (hs : Cover I s) (e : E) (i : Bool) :
    count u.all ((partition I s).r (hub e i)) = 3 := by
  obtain ⟨t, ht, st, uniq⟩ := hs e
  apply u.exact_count _ [hub e false, hub e true, pin e t ht] (by simp)
  intro x
  change label s (hub e i) = label s x ↔ _
  cases x with
  | hub f j => cases j <;> simp [label, eq_comm]
  | pin f r hr => simp [label]; split <;> simp <;> grind

theorem unselected_size {e t} (he : I.inc e t) (st : ¬ s t) :
    count u.all ((partition I s).r (pin e t he)) = 3 := by
  obtain ⟨a,b,c,hab,hac,hbc,h⟩ := I.col t
  let l : List (Vertex I) := [pin a t ((h a).mpr (by simp)),
    pin b t ((h b).mpr (by simp)), pin c t ((h c).mpr (by simp))]
  refine u.exact_count _ l (by simp [l, hab, hac, hbc]) ?_
  intro y
  change label s (pin e t he) = label s y ↔ _
  cases y with
  | hub f j => simp [label, st, l]
  | pin f r hr =>
    by_cases tr : t = r
    · subst r; simpa [label, l, st] using (h f).mp hr
    · simp [label, l, st, Ne.symm tr]; split <;> simp [tr]

theorem block_size (hs : Cover I s) (x : Vertex I) :
    count u.all ((partition I s).r x) = 3 := by
  cases x with
  | hub e i => exact hub_size u hs e i
  | pin e t he =>
    by_cases st : s t
    · have h : (partition I s).r (pin e t he) (hub e false) := by
        change label s _ = label s _
        simp [label, st]
      rw [same_block h]
      exact hub_size u hs e false
    exact unselected_size u he st

theorem completeness (hs : Cover I s) (x : Vertex I) :
    error u (partition I s) x = 2 := by
  have h := count_diff_sub u.all (near I x) ((partition I s).r x) (inside hs x)
  rw [degree, block_size u hs] at h
  unfold error
  omega

/-- In a feasible partition each hub block is contained in the two hubs
and just one pin. This also excludes budget one on nonempty inputs. -/
theorem hub_lower {P : Setoid (Vertex I)} (b : Budget u P 2) (e : E) :
    2 ≤ error u P (hub e false) := by
  obtain ⟨w, hw, hw0, hw1⟩ := b.third (hub e false) (hub e false) (hub e true)
  have ew := b.clique hw
  cases w with
  | hub f j => cases j <;> simp [near] at * <;> grind
  | pin f t h =>
    change e = f at ew
    subst f
    have le := u.upper (P.r (hub e false)) [hub e false, hub e true, pin e t h] (by
      intro y hy
      have h1 := b.clique hy
      have h2 := b.clique (P.iseqv.trans (P.iseqv.symm hw) hy)
      cases y with
      | hub g j => cases j <;> simp [near] at * <;> grind
      | pin g r _ => simp [near] at *; grind)
    have lb := count_le_diff u.all (near I (hub e false)) (P.r (hub e false))
    rw [degree] at lb
    simp at le
    unfold error
    omega

end Astra
