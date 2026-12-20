import Flip

namespace General.Compressed.Decoder.Flip
open Finset
theorem mass_labels {R A : Type*} [Fintype R] [Fintype A] [DecidableEq A]
    (f : R → A) (B : ℕ) (hB : 0 < B) :
    ∃ S : Finset A, S.card ≤ B ∧ ∀ a ∉ S,
      ((Finset.univ.filter (fun r => f r = a)).card : ℝ) ≤ (1 / (B:ℝ)) * Fintype.card R := by
  have hBr : (0:ℝ) < B := by exact_mod_cast hB
  have hsum : ∑ a, ((Finset.univ.filter (fun r => f r = a)).card : ℝ) = Fintype.card R := by
    simpa using Finset.sum_fiberwise Finset.univ f (fun _ => (1 : ℝ))
  set S := Finset.univ.filter (fun a => (Fintype.card R : ℝ) / B <
    ((Finset.univ.filter (fun r => f r = a)).card : ℝ)) with hS
  refine ⟨S, ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with h | h
    · rw [h]; simp
    have h1 : ∑ a ∈ S, (Fintype.card R : ℝ) / B
        < ∑ a ∈ S, ((Finset.univ.filter (fun r => f r = a)).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty h (fun a ha => by
        rw [hS] at ha; exact (Finset.mem_filter.mp ha).2)
    have h2 : ∑ a ∈ S, ((Finset.univ.filter (fun r => f r = a)).card : ℝ)
        ≤ ∑ a, ((Finset.univ.filter (fun r => f r = a)).card : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => Nat.cast_nonneg _)
    rw [hsum] at h2
    have h3 := h1.trans_le h2
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_div_assoc, div_lt_iff₀ hBr, mul_comm _ (B : ℝ)] at h3
    exact_mod_cast (lt_of_mul_lt_mul_right h3 (Nat.cast_nonneg _)).le
  · intro a ha
    simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at ha
    exact ha.trans_eq (by ring)

variable {m n : ℕ} {D : Decoder m n} {T : ViewTest m}
    {U A : Type} [DecidableEq A] [Fintype A] [Nonempty A] (F : D.Flip T U A)

theorem project {ok : ℕ → Point → Bool} {L B : ℕ} {δ : ℝ}
    (shared : F.Sound ok L δ) (pos : 0 < B) :
    D.ProjectSound T ok (B*L) (B*δ + 1/B) := by
  classical
  intro i hi q x
  choose H hH hout using fun v => mass_labels (F.proj i q v) B pos
  obtain ⟨g,hg⟩ := exists_selectors_aux H B hH
  let X := fun e : D.Rows T => x e.2.val e.1.val
  let Y := fun e => F.claim i e (X e)
  let Y' := fun e => if Y e ∈ H (F.center i e) then Y e else g ⟨0,pos⟩ (F.center i e)
  have covers (e) : ∃ k, g k (F.center i e) = Y' e := by
    unfold Y'
    split
    · exact hg _ _ (by assumption)
    · exact ⟨⟨0,pos⟩, rfl⟩
  obtain ⟨S,hs,hb⟩ := combine_lists (F.center i) (F.cost (ok := ok) i q)
    (F.nonneg i q) (F.anti i q) L _ (shared i hi q) B Y' g covers
  refine ⟨S,hs,?_⟩
  have cmp (e : D.Rows T) : D.rowCost T i q e (X e) S ≤
      F.cost i q e (Y' e) S + 1 / B * D.reads := by
    refine (F.compare i hi q e (X e) S).trans ?_
    unfold Y'
    split
    · exact le_add_of_nonneg_right (by positivity)
    next h =>
      have lt := hout _ (Y e) h
      rw [Fintype.card_fin] at lt
      exact ((F.upper i q e (Y e) S).trans lt).trans
        (le_add_of_nonneg_left (F.nonneg i q e _ S))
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

theorem at_rate {ok : ℕ → Point → Bool} {L t : ℕ}
    (shared : F.Sound ok L (1 / (4 * (t : ℝ)^2))) (ht : 0 < t) :
    D.ProjectSound T ok (2*t*L) (1/t) := by
  have eq : ((2*t : ℕ) : ℝ) * (1 / (4 * (t : ℝ)^2)) + 1 / ((2*t : ℕ) : ℝ) = 1/t := by
    push_cast
    field_simp
    ring
  rw [← eq]
  exact F.project shared (by positivity)

end General.Compressed.Decoder.Flip
