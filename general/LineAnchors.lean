import LineIncidence

/-! Discard bad lines and ambiguous locations, then pass to a dense
set of points at which many directions have a unique prediction. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

noncomputable def trim {Z : Type} [Fintype Z] [DecidableEq Z]
    (h : Z → ℝ) (bad : Finset Z) (t : ℝ) (z : Z) :=
  if (∑ i, h i) < t ∨ z ∈ bad then 0 else h z

theorem trim_loss {Z : Type} [Fintype Z] [DecidableEq Z] (h : Z → ℝ)
    (bad : Finset Z) {t : ℝ} (one : ∀ i, h i ≤ 1) (few : (bad.card : ℝ) ≤ t) :
    (∑ z, h z) - 2*t ≤ ∑ z, trim h bad t z := by
  by_cases low : (∑ z, h z) < t
  · simp only [trim,low,true_or,ite_true,sum_const_zero]
    linarith [Nat.cast_nonneg (α := ℝ) bad.card]
  have sub : ∑ z, h z ≤ ∑ z, (trim h bad t z + if z ∈ bad then 1 else 0) := by
    refine sum_le_sum fun z _ => ?_
    by_cases hz : z ∈ bad
    · simpa [trim,hz] using one z
    · simp [trim,hz,low]
  rw [sum_add_distrib,← sum_filter] at sub
  simp only [filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] at sub
  linarith [Nat.cast_nonneg (α := ℝ) bad.card]

theorem many_anchors {X V : Type} [Fintype X] (D : Finset V) (ne : D.Nonempty)
    (W : X → V → ℝ) (one : ∀ x, ∀ v ∈ D, W x v ≤ 1) {ε : ℝ} (he : 0 ≤ ε)
    (mass : 3*ε*Fintype.card X*D.card ≤ ∑ x, ∑ v ∈ D, W x v) :
    ε*Fintype.card X ≤ ((univ.filter fun x => 2*ε*D.card ≤ ∑ v ∈ D, W x v).card : ℝ) := by
  let t := 2*ε*D.card
  have b : ∑ x, ∑ v ∈ D, W x v ≤ ∑ x, (t + if t ≤ ∑ v ∈ D, W x v then (D.card : ℝ) else 0) := by
    refine sum_le_sum fun x _ => ?_
    split
    · have h : ∑ v ∈ D, W x v ≤ ∑ _v ∈ D, (1 : ℝ) := sum_le_sum (one x)
      refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ t by unfold t; positivity))
      simpa using h
    next h => simpa using (lt_of_not_ge h).le
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at b
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < D.card by exact_mod_cast card_pos.mpr ne)
  unfold t at b
  linarith only [b,mass]

theorem dense_anchors (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (H : Set (Vec F n) → F → ℝ) (one : ∀ L z, H L z ≤ 1)
    (bad : Set (Vec F n) → Finset F) {ε : ℝ} (he : 0 ≤ ε)
    (few : ∀ L ∈ lines F n, ((bad L).card : ℝ) ≤ ε * Fintype.card F)
    (mass : 5*ε*(lines F n).card*Fintype.card F ≤ ∑ L ∈ lines F n, ∑ z, H L z)
    (ne : (univ.erase (0 : Vec F n)).Nonempty) :
    let G := fun L => trim (H L) (bad L) (ε * Fintype.card F)
    let D := univ.erase (0 : Vec F n)
    ε * Fintype.card (Vec F n) ≤ ((univ.filter fun x =>
      2*ε*D.card ≤ ∑ w ∈ D, anchorScore v G x (support (x,w))).card : ℝ) := by
  intro G D
  refine many_anchors D ne (fun x w => anchorScore v G x (support (x,w))) ?_ he ?_
  · intro x w hw
    let L := support (x,w)
    have hL : L ∈ lines F n := mem_image.mpr
      ⟨(x,w),mem_filter.mpr ⟨mem_univ _,ne_of_mem_erase hw⟩,rfl⟩
    have mem : x ∈ support (v L) := by rw [(hv L hL).2]; exact ⟨0,by simp [line]⟩
    obtain ⟨z,hz⟩ := mem
    change anchorScore v G x L ≤ 1
    calc _ = G L z := (congrArg (fun y => anchorScore v G y L) hz.symm).trans
           (anchor_at v G (mem_filter.mp (hv L hL).1).2 z)
         _ ≤ 1 := by
           unfold G trim
           split
           · norm_num
           · exact one L z
  · refine point_mass v hv (anchorScore v G) ?_
    have e : (∑ L ∈ lines F n, ∑ z, anchorScore v G (line (v L) z) L) =
        ∑ L ∈ lines F n, ∑ z, G L z := by
      exact sum_congr rfl fun L hL => sum_congr rfl fun z _ =>
        anchor_at v G (mem_filter.mp (hv L hL).1).2 z
    rw [e]
    have b := sum_le_sum (s := lines F n) fun L hL =>
      trim_loss (H L) (bad L) (one L) (few L hL)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at b
    unfold G
    linarith only [mass,b]

end General.Compressed.LineTest
