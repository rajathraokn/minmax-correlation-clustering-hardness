import ProjectionSplit

/-! Move the requested symbol outside the left proof. We pay for the
number of plausible labels per shared vertex and an explicit tail error. -/
namespace General.Compressed.Decoder

open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

abbrev Rows := Fin T.slots × Fin D.coins

noncomputable def rowCost {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n)
    (e : D.Rows T) (a : Cube n) (S : Finset (ValidView m ok i)) : ℝ :=
  ∑ s ∈ range D.reads, miss T e.1.val S
    (D.project (i,e.1.val) e.2.val s a (q (D.query (i,e.1.val) e.2.val s)))

theorem rowCost_nonneg {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n)
    (e : D.Rows T) (a : Cube n) (S : Finset (ValidView m ok i)) :
    0 ≤ D.rowCost T i q e a S :=
  sum_nonneg fun _ _ => by unfold miss; split <;> norm_num

theorem rowCost_anti {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n)
    (e : D.Rows T) (a : Cube n) : Antitone (D.rowCost T (ok := ok) i q e a) := by
  intro S S' h
  refine sum_le_sum fun s _ => ?_
  unfold miss
  split
  · split <;> norm_num
  next hmiss =>
    split
    next hc =>
      exfalso
      apply hmiss
      rcases hc with h0 | ⟨y,hy,he⟩
      · exact Or.inl h0
      · exact Or.inr ⟨y,h hy,he⟩
    · exact le_rfl

/-- Graph list soundness for one labeling of each shared left vertex.
The vertex map may identify many symbol and coin pairs. -/
def SharedSound {U : Type} (u : ℕ → D.Rows T → U)
    (ok : ℕ → Point → Bool) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ (q : ℕ → Cube n) (f : U → Cube n),
    ∃ S : Finset (ValidView m ok i), S.card ≤ L ∧
      ∑ e, D.rowCost T i q e (f (u i e)) S ≤ δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ)

/-- Only labels with appreciable agreement require selectors. -/
def Candidates {U : Type} (u : ℕ → D.Rows T → U)
    (ok : ℕ → Point → Bool) (B : ℕ) (τ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ q : ℕ → Cube n, ∃ A : U → Finset (Cube n),
    (∀ v, (A v).card ≤ B) ∧ ∀ e a, a ∉ A (u i e) →
      D.rowCost T (ok := ok) i q e a ∅ ≤ τ * D.reads

theorem project_of_shared {U : Type} {u : ℕ → D.Rows T → U}
    {ok : ℕ → Point → Bool} {L B : ℕ} {δ τ : ℝ}
    (shared : D.SharedSound T u ok L δ)
    (cand : D.Candidates T u ok B τ) (pos : 0 < B) (nn : 0 ≤ τ) :
    D.ProjectSound T ok (B*L) (B*δ + τ) := by
  classical
  intro i hi q x
  obtain ⟨A,hA,hout⟩ := cand i hi q
  obtain ⟨g,hg⟩ := exists_selectors_aux A B hA
  let X := fun e : D.Rows T => x e.2.val e.1.val
  let X' := fun e => if X e ∈ A (u i e) then X e else g ⟨0,pos⟩ (u i e)
  have covers (e) : ∃ k, g k (u i e) = X' e := by
    unfold X'
    split
    · exact hg _ _ (by assumption)
    · exact ⟨⟨0,pos⟩, rfl⟩
  obtain ⟨S,hs,hb⟩ := combine_lists (u i) (D.rowCost T (ok := ok) i q)
    (D.rowCost_nonneg T i q) (D.rowCost_anti T i q) L _ (shared i hi q) B X' g covers
  refine ⟨S,hs,?_⟩
  have cmp (e : D.Rows T) : D.rowCost T i q e (X e) S ≤
      D.rowCost T i q e (X' e) S + τ * D.reads := by
    unfold X'
    split
    · exact le_add_of_nonneg_right (by positivity)
    next h =>
      exact ((D.rowCost_anti T i q e (X e) (empty_subset S)).trans
        (hout e _ h)).trans (le_add_of_nonneg_left (D.rowCost_nonneg T i q e _ S))
  have hs' := sum_le_sum (s := univ) (fun e _ => cmp e)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at hs'
  have eq : Fintype.card (D.Rows T) = T.slots * D.coins := by simp [Rows]
  rw [eq] at hs'
  have endBound := hs'.trans (add_le_add_left hb _)
  rw [Fintype.sum_prod_type] at endBound
  simp_rw [sum_range (n := T.slots), sum_range (n := D.coins)]
  refine endBound.trans (le_of_eq ?_)
  push_cast
  ring

end General.Compressed.Decoder
