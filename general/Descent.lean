import Fold

namespace General.Compressed

variable {b m : ℕ}

def shiftTest (S : Finset (Cube (m+1))) (f : Fin (b+1) → Cube m) :
    Probe (Cube (m+1)) b := (S,fun i => S ∪ moved S (f i))

theorem shift_legal {S : Finset (Cube (m+1))} {f : Fin (b+1) → Cube m}
    (h : Apart (moved S ∘ f)) : Legal (shiftTest S f) := by
  intro i j hij x
  simp only [shiftTest,Finset.mem_union]
  have sep : x ∈ moved S (f i) → x ∉ moved S (f j) := fun hx => Finset.disjoint_left.mp (h i j hij) hx
  tauto

def ShiftOK (b : ℕ) (A : Finset (Cube (m+1)) → Prop) : Prop :=
  ∀ S : Finset (Cube (m+1)), S.card ≤ b → ∀ f : Fin (b+1) → Cube m,
    Apart (moved S ∘ f) → Pass A (shiftTest S f)

/-- At most b³ shifts make an active set inactive. There is no need to
exclude shifts intersecting the center when testing the unions. -/
theorem bad_shifts {A : Finset (Cube (m+1)) → Prop} (h : ShiftOK b A)
    (zero : ¬ A ∅) (S : Finset (Cube (m+1))) (small : S.card ≤ b) (active : A S) :
    ∃ B : Finset (Cube m), B.card ≤ b*(b*b) ∧ ∀ t ∉ B, A (S ∪ moved S t) := by
  classical
  let I := Finset.univ.filter fun t => ¬ A (S ∪ moved S t)
  have pack : ∀ f : Fin (b+1) → Cube m, (∀ i, f i ∈ I) → ¬ Apart (moved S ∘ f) := by
    intro f hf dis
    obtain ⟨i,hi⟩ := h S small f dis
    exact (Finset.mem_filter.mp (hf i)).2 (hi.mpr active)
  have ne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp fun he => zero (he ▸ active)
  obtain ⟨H,sz,cover⟩ := hit I (moved S) (fun _ _ => Finset.card_image_le.trans small)
    (fun t _ => ne.image (mate t)) pack
  refine ⟨forbid S H,(forbid_card _ _).trans (Nat.mul_le_mul small sz),?_⟩
  intro t ht
  by_contra hn
  exact cover t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩) (clear S H t ht)

theorem avoid {B : Finset (Cube m)} (h : B.card < 2^m) : ∃ t, t ∉ B := by
  obtain ⟨t,_,ht⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (by rwa [Finset.card_univ,cube_card] : B.card < _)
  exact ⟨t,ht⟩

/-- Enough shifts for a joint choice, with room for collision avoidance. -/
def cutoff (b : ℕ) := 2*(b+1)^4

theorem descend (big : cutoff b < 2^m) {A : Finset (Cube (m+1)) → Prop}
    (zero : ¬ A ∅) (h : ShiftOK b A) (next : ∀ t : Cube m, NoPack b (A ∘ pull (fold t))) :
    NoPack b A := by
  classical
  intro s small act dis
  choose B size safe using fun i => bad_shifts h zero (s i) (small i) (act i)
  let J := Finset.univ.biUnion s
  have js : J.card ≤ (b+1)*b := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ s b (fun i _ => small i)
  have bs : (Finset.univ.biUnion B).card ≤ (b+1)*(b*(b*b)) := by
    simpa using Finset.card_biUnion_le_card_mul Finset.univ B _ (fun i _ => size i)
  have budget : (forbid J J ∪ Finset.univ.biUnion B).card < 2^m := by
    apply lt_of_le_of_lt _ big
    refine (Finset.card_union_le ..).trans ((Nat.add_le_add
      ((forbid_card J J).trans (Nat.mul_le_mul js js)) bs).trans ?_)
    unfold cutoff
    calc
      _ ≤ ((b+1)*(b+1))*((b+1)*(b+1)) + (b+1)*((b+1)*((b+1)*(b+1))) := by gcongr <;> omega
      _ = _ := by ring
  obtain ⟨t,ht⟩ := avoid budget
  have good := not_or.mp (mt Finset.mem_union.mpr ht)
  apply next t (fun i => (s i).image (fold t)) (fun i => Finset.card_image_le.trans (small i))
  · intro i
    rw [Function.comp_apply,pull_image]
    exact safe i t fun hi => good.2 (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hi⟩)
  intro i j hij
  apply disjoint_fold _ _ _ (dis i j hij)
  have inc (a) : s a ⊆ J := Finset.subset_biUnion_of_mem s (Finset.mem_univ a)
  exact fun ha => good.1 (Finset.image_mono (fun p => diff p.1 p.2) (Finset.product_subset_product (inc i) (inc j)) ha)

end General.Compressed
