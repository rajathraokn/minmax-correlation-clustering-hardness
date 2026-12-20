import Projection

namespace General.Compressed.Decoder
/-- Main list-decoding lemma: if every assignment `x` on edges is covered by `B`
vertex-labellings (selectors), then the list-decoding guarantee for single
labellings lifts to `x` with list size `B * L` and error `B * δ`. -/
theorem combine_lists {E U A W : Type*} [Fintype E]
    (u : E → U) (bad : E → A → Finset W → ℝ)
    (hnn : ∀ e a S, 0 ≤ bad e a S)
    (hanti : ∀ e a, Antitone (bad e a))
    (L : ℕ) (δ : ℝ)
    (hgood : ∀ f : U → A, ∃ S : Finset W, S.card ≤ L ∧ ∑ e, bad e (f (u e)) S ≤ δ)
    (B : ℕ) (x : E → A) (f : Fin B → U → A)
    (hf : ∀ e, ∃ i, f i (u e) = x e) :
    ∃ S : Finset W, S.card ≤ B * L ∧ ∑ e, bad e (x e) S ≤ (B : ℝ) * δ := by
  classical
  choose S hScard hSbad using fun i : Fin B => hgood (f i)
  refine ⟨Finset.univ.biUnion S, ?_, ?_⟩
  · calc (Finset.univ.biUnion S).card ≤ ∑ i, (S i).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin B, L := Finset.sum_le_sum fun i _ => hScard i
      _ = B * L := by simp
  · have key : ∀ e, bad e (x e) (Finset.univ.biUnion S)
        ≤ ∑ i, bad e (f i (u e)) (S i) := by
      intro e
      obtain ⟨i, hi⟩ := hf e
      calc bad e (x e) (Finset.univ.biUnion S) ≤ bad e (x e) (S i) :=
            hanti e (x e)
              (show S i ≤ Finset.univ.biUnion S from
                Finset.subset_biUnion_of_mem S (Finset.mem_univ i))
        _ = bad e (f i (u e)) (S i) := by rw [hi]
        _ ≤ ∑ j, bad e (f j (u e)) (S j) :=
            Finset.single_le_sum (f := fun j => bad e (f j (u e)) (S j))
              (fun j _ => hnn _ _ _) (Finset.mem_univ i)
    calc ∑ e, bad e (x e) (Finset.univ.biUnion S)
          ≤ ∑ e, ∑ i, bad e (f i (u e)) (S i) :=
          Finset.sum_le_sum fun e _ => key e
      _ = ∑ i, ∑ e, bad e (f i (u e)) (S i) := Finset.sum_comm
      _ ≤ ∑ _i : Fin B, δ := Finset.sum_le_sum fun i _ => hSbad i
      _ = (B : ℝ) * δ := by simp

/-- Abstract selector construction: if each vertex has at most `B` admissible
labels, there are `B` labellings covering all of them. -/
theorem exists_selectors_aux {U A : Type*} [Nonempty A] (T : U → Finset A) (B : ℕ)
    (hT : ∀ v, (T v).card ≤ B) :
    ∃ g : Fin B → U → A, ∀ v, ∀ a ∈ T v, ∃ i, g i v = a := by
  refine ⟨fun i v => if h : (i : ℕ) < (T v).card then
      ((T v).equivFin.symm ⟨i, h⟩ : A) else Classical.choice ‹Nonempty A›, ?_⟩
  intro v a ha
  have key : (T v).equivFin.symm ((T v).equivFin ⟨a, ha⟩) = ⟨a, ha⟩ :=
    Equiv.symm_apply_apply _ _
  refine ⟨⟨(T v).equivFin ⟨a, ha⟩,
    lt_of_lt_of_le ((T v).equivFin ⟨a, ha⟩).isLt (hT v)⟩, ?_⟩
  show (if h : ((T v).equivFin ⟨a, ha⟩ : ℕ) < (T v).card then
      ((T v).equivFin.symm ⟨_, h⟩ : A) else Classical.arbitrary A) = a
  rw [dite_eq_left ((T v).equivFin ⟨a, ha⟩).isLt]
  exact congrArg Subtype.val key

/-- Selectors from a per-vertex bound on the number of distinct values of `x`. -/
theorem selectors_of_card_le {E U A : Type*} [Fintype E] [DecidableEq U] [DecidableEq A]
    [Nonempty A] (u : E → U) (x : E → A) (B : ℕ)
    (hB : ∀ v : U, ((Finset.univ.filter fun e => u e = v).image x).card ≤ B) :
    ∃ f : Fin B → U → A, ∀ e, ∃ i, f i (u e) = x e := by
  obtain ⟨g, hg⟩ := exists_selectors_aux
    (fun v => (Finset.univ.filter fun e => u e = v).image x) B hB
  exact ⟨g, fun e => hg (u e) (x e)
    (Finset.mem_image_of_mem x (Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩))⟩

/-- Combined statement: list decoding from a per-vertex distinct-value bound. -/
theorem combine_lists_of_card_le {E U A W : Type*} [Fintype E] [DecidableEq U]
    [DecidableEq A] [Nonempty A]
    (u : E → U) (bad : E → A → Finset W → ℝ)
    (hnn : ∀ e a S, 0 ≤ bad e a S)
    (hanti : ∀ e a, Antitone (bad e a))
    (L : ℕ) (δ : ℝ)
    (hgood : ∀ f : U → A, ∃ S : Finset W, S.card ≤ L ∧ ∑ e, bad e (f (u e)) S ≤ δ)
    (B : ℕ) (x : E → A)
    (hB : ∀ v : U, ((Finset.univ.filter fun e => u e = v).image x).card ≤ B) :
    ∃ S : Finset W, S.card ≤ B * L ∧ ∑ e, bad e (x e) S ≤ (B : ℝ) * δ := by
  obtain ⟨f, hf⟩ := selectors_of_card_le u x B hB
  exact combine_lists u bad hnn hanti L δ hgood B x f hf

end General.Compressed.Decoder
