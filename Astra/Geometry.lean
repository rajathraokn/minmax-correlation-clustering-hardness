import Astra.Instance
import Astra.Metric

namespace Astra

variable {V E T : Type}

theorem Enum.upper (u : Enum V) (p : V → Prop) (xs : List V) (h : ∀ x, p x → x ∈ xs) :
    count u.all p ≤ xs.length := by
  classical
  unfold count
  apply List.Nodup.length_le_of_subset (u.nodup.sublist (List.filter_sublist ..))
  intro x hx
  exact h x (by simpa using (List.mem_filter.mp hx).2)

theorem Enum.exact_count (u : Enum V) (p : V → Prop) (xs : List V)
    (hd : xs.Nodup) (h : ∀ x, p x ↔ x ∈ xs) : count u.all p = xs.length := by
  classical
  refine Nat.le_antisymm (u.upper p xs (fun x => (h x).mp)) ?_
  unfold count
  apply hd.length_le_of_subset
  intro x hx
  exact List.mem_filter.mpr ⟨u.mem x, by simpa using (h x).mpr hx⟩

open Vertex
variable {I : Instance E T} (u : Enum (Vertex I))

theorem degree (x : Vertex I) : count u.all (near I x) = 5 := by
  cases x with
  | hub e i =>
    obtain ⟨a,b,c,hab,hac,hbc,h⟩ := I.row e
    let l : List (Vertex I) := [hub e false, hub e true,
      pin e a ((h a).mpr (by simp)), pin e b ((h b).mpr (by simp)), pin e c ((h c).mpr (by simp))]
    refine u.exact_count _ l (by simp [l, hab, hac, hbc]) ?_
    rintro (⟨f, j⟩ | ⟨f,t,ht⟩)
    · cases j <;> simp [near, l, eq_comm]
    · by_cases ef : e = f
      · subst f
        simpa [near, l] using (h t).mp ht
      · simp [near, l, ef, Ne.symm ef]
  | pin e t ht =>
    obtain ⟨a,b,c,hab,hac,hbc,h⟩ := I.col t
    let l : List (Vertex I) := [hub e false, hub e true,
      pin a t ((h a).mpr (by simp)), pin b t ((h b).mpr (by simp)), pin c t ((h c).mpr (by simp))]
    refine u.exact_count _ l (by simp [l, hab, hac, hbc]) ?_
    rintro (⟨f, j⟩ | ⟨f,r,hr⟩)
    · cases j <;> simp [near, l, eq_comm]
    · by_cases tr : t = r
      · subst r
        simpa [near, l] using (h f).mp hr
      · simp [near, l, tr, Ne.symm tr]

private theorem mixed (e f : E) (i : Bool) (t : T) (ht : I.inc f t) (hne : e ≠ f) :
    count u.all (fun z => near I (hub e i) z ∧ near I (pin f t ht) z) ≤ 2 := by
  by_cases h : I.inc e t
  · apply Nat.le_trans (u.upper _ [pin e t h] ?_) (by simp)
    rintro (⟨g,j⟩ | ⟨g,r,hr⟩) <;> simp [near] <;> grind
  · apply Nat.le_trans (u.upper _ [] ?_) (by simp)
    rintro (⟨g,j⟩ | ⟨g,r,hr⟩) <;> simp [near] <;> grind

theorem few_common (x y : Vertex I) (h : ¬ near I x y) :
    count u.all (fun z => near I x z ∧ near I y z) ≤ 2 := by
  match x, y with
  | hub e i, hub f j =>
    apply Nat.le_trans (u.upper _ [] ?_) (by simp)
    rintro (⟨g,k⟩ | ⟨g,r,hr⟩) <;> simp [near] at * <;> grind
  | hub e i, pin f t ht => exact mixed u e f i t ht h
  | pin f t ht, hub e i =>
    simpa only [and_comm] using mixed u e f i t ht (Ne.symm h)
  | pin e t _, pin f s _ =>
    apply u.upper _ [hub e false, hub e true]
    rintro (⟨g,k⟩ | ⟨g,r,hr⟩)
    · cases k <;> simp [near] <;> grind
    · simp [near] at *; grind

end Astra
