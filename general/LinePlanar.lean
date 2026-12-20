import LinePlaneLoss
import ScalarRepair

/-! A purely planar target. The remaining estimate concerns total error
on random affine images of the plane. No global polynomial is assumed. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def noiseBudget (d : ℕ) (ε : ℝ) := ε^2 / (8*((d : ℝ)+2)^3)

def Planar (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (t ε : ℝ) : Prop :=
  ∀ (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n) (p : Set (Vec F n) → F → F),
    (∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L) →
    (∀ L ∈ lines F n, Low d (p L)) →
    ε * Fintype.card (Vec F n) ≤ ((anchors f v p d t ε).card : ℝ) →
    PlaneEvidence d (anchors f v p d t ε) (correct d t f v) (ε*noiseBudget d ε/2)

theorem repair_of_planar {t ε : ℝ} (he : 0 < ε) (le : ε ≤ 1)
    (room : d+2 ≤ Fintype.card F) (wide : n*(d+1) < Fintype.card F)
    (planes : Planar F n d t ε) : Repair F n d t ε := by
  intro f v p hv hp dense
  let S := anchors f v p d t ε
  have ne : S.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by positivity) dense))
  let δ := noiseBudget d ε
  have hd : 0 < δ := by unfold δ noiseBudget; positivity
  have q : (2 : ℝ) ≤ Fintype.card F := by exact_mod_cast (show 2 ≤ Fintype.card F by omega)
  have budget : ε*δ/2 * Fintype.card (Vec F n) * Fintype.card F ≤
      S.card * δ * ((Fintype.card F : ℝ)-1) := by
    have e : ε * Fintype.card (Vec F n) * δ ≤ S.card * δ :=
      mul_le_mul_of_nonneg_right dense hd.le
    have a := mul_le_mul_of_nonneg_right e (show 0 ≤ (Fintype.card F : ℝ) by positivity)
    have b := mul_le_mul_of_nonneg_left q (show 0 ≤ (S.card : ℝ) * δ by positivity)
    linarith only [a,b]
  obtain ⟨x,hx,c⟩ := plane_average S _ (planes f v p hv hp dense) ne budget
  have e2 : ε^2 ≤ 1 := pow_le_one₀ he.le le
  have small : 4*((d : ℝ)+2)^3 * δ < 1 := by
    unfold δ noiseBudget
    field_simp
    linarith
  obtain ⟨g,hg,b⟩ := low_error hd.le room wide small c
  refine ⟨x,hx,g,hg,le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) b⟩
  apply sub_le_sub_left
  unfold δ noiseBudget
  field_simp
  nlinarith [show 0 ≤ (d : ℝ) * ε^2 by positivity]

end General.Compressed.LineTest

namespace General.Compressed.ClauseField
open LineTest

def ScalarPlanar (a N : ℕ) :=
  Planar (Scalar (5+a*2) N) (dim N+1) (proofDegree (side N) (dim N))
    ((tolerance N)^8/2) (tolerance N)

theorem repair_of_planes {a N : ℕ} (h : 4 ≤ N) (planes : ScalarPlanar a N) :
    ScalarRepair a N := by
  have l := side_large h
  have pos : 0 < side N := by omega
  have r : 2 ≤ (side N : ℝ) := by exact_mod_cast l
  let k := 5+a*2
  have q := (scalar_bounds k h).2.1
  have power : (side N)^13 ≤ rows k N := Nat.pow_le_pow_right pos (by omega : 13 ≤ 16+k)
  obtain ⟨degree,_,prod,_⟩ := degree_bounds _ _ l (dim_small N)
  have b := degree.trans (Nat.pow_le_pow_right pos (by decide : 10 ≤ 13))
  refine repair_of_planar (by unfold tolerance; positivity) ?_ ?_ ?_ planes
  · unfold tolerance
    field_simp
    linarith
  · rw [ZMod.card]
    unfold k at *
    omega
  · rw [ZMod.card,Nat.mul_add,Nat.mul_one,Nat.mul_comm]
    have m := Nat.mul_le_mul_left (proofDegree (side N) (dim N))
      (show dim N+1 ≤ 3+dim N by omega)
    unfold k at *
    omega

noncomputable def planarOuter (a A C : ℕ) (ha : 48 ≤ a)
    (planes : ∀ φ, ScalarPlanar a (paddedSize A C φ)) :=
  repairedOuter a A C ha fun φ => repair_of_planes (padded_four A C φ) (planes φ)

end General.Compressed.ClauseField
