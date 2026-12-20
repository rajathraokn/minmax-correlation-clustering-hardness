import PlaneList

namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def thin (t : ℝ) (f g : F × F → F) :=
  univ.filter fun p : (F × F) × (F × F) =>
    (∑ z : F, hit (f (p.1+z • p.2)) (g (p.1+z • p.2))) < t*Fintype.card F

noncomputable def fragile (d : ℕ) (t : ℝ) (f : F × F → F) :=
  (explanations d t f).biUnion (thin t f)

theorem few_fragile (f : F × F → F) {t β : ℝ} (ht : 0 < t)
    (rate : 4*(d : ℝ) ≤ t^2 * Fintype.card F)
    (budget : 8 ≤ β * Fintype.card F * t^4) :
    ((fragile d t f).card : ℝ) ≤ β * (Fintype.card F : ℝ)^4 := by
  let q := (Fintype.card F : ℝ)
  let C := explanations d t f
  have pq : 0 < q := by unfold q; positivity
  have per (g) (hg : g ∈ C) : ((thin t f g).card : ℝ) * (t/2*q)^2 ≤ q * (q*q)^2 := by
    have b := sampler (F := F) (fun x => hit (f x) (g x))
      (fun x => hit_nonneg _ _) (fun x => by unfold hit; split <;> norm_num)
      (t := t) (r := t/2) (by positivity) (mem_filter.mp hg).2
    simpa only [thin,q,Fintype.card_prod,Nat.cast_mul] using b
  have total : ((fragile d t f).card : ℝ) * (t/2*q)^2 ≤ (C.card : ℝ) * (q*(q*q)^2) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_biUnion_le : (C.biUnion (thin t f)).card ≤
        ∑ g ∈ C, (thin t f g).card)) (sq_nonneg _)) ?_
    rw [Nat.cast_sum,sum_mul]
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum per
  have cnt : (C.card : ℝ) * t^2 ≤ 2 := explanation_count f ht rate
  change 8 ≤ β*q*t^4 at budget
  change _ ≤ β*q^4
  apply le_of_mul_le_mul_right _ (show 0 < t^4*q^2 by positivity)
  linarith only [mul_le_mul_of_nonneg_right total (sq_nonneg t),
    mul_le_mul_of_nonneg_right cnt (show 0 ≤ q^5 by positivity),
    mul_le_mul_of_nonneg_right budget (show 0 ≤ q^5 by positivity)]

end General.Compressed.LineTest
