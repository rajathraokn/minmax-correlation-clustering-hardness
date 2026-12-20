import LineLowError

/-! Average over all affine maps from a plane, including those of
lower rank. For an anchor off a horizontal row in the domain, the
image of the anchor, row origin and row direction are independent.
There is no conditioning on how many anchors lie in a plane. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] {n : ℕ}

abbrev Plane (F : Type) (n : ℕ) := Vec F n × Vec F n × Vec F n

def rowBase (w : Plane F n) (u : F) := w.1 + u • w.2.2
def onPlane (w : Plane F n) (a : F × F) := rowBase w a.2 + a.1 • w.2.1

def planeEquiv (a : F × F) {u : F} (hu : u ≠ a.2) : Equiv.Perm (Plane F n) where
  toFun w := (onPlane w a,rowBase w u,w.2.1)
  invFun z :=
    let c := (a.2-u)⁻¹ • (z.1 - a.1 • z.2.2 - z.2.1)
    (z.2.1 - u • c,z.2.2,c)
  left_inv := by
    rintro ⟨y,b,c⟩
    have h : a.2-u ≠ 0 := sub_ne_zero.mpr hu.symm
    simp only [onPlane,rowBase,add_sub_cancel_right]
    rw [show y + a.2 • c - (y + u • c) = (a.2-u) • c by rw [sub_smul]; abel,
      inv_smul_smul₀ h,add_sub_cancel_right]
  right_inv := by
    rintro ⟨x,y,b⟩
    have h : a.2-u ≠ 0 := sub_ne_zero.mpr hu.symm
    let c := (a.2-u)⁻¹ • (x-a.1 • b-y)
    have h1 : y - u • c + a.2 • c + a.1 • b = x := by
      rw [show y-u • c+a.2 • c = y+(a.2-u) • c by rw [sub_smul]; abel]
      unfold c
      rw [smul_inv_smul₀ h]
      abel
    unfold c at h1
    simp only [onPlane,rowBase,h1,sub_add_cancel]

variable [Fintype F] [DecidableEq F]

theorem off_row (G : Plane F n → ℝ) (nonneg : ∀ z, 0 ≤ G z) (a : F × F) :
    ((Fintype.card F : ℝ)-1) * (∑ z, G z) ≤
      ∑ w : Plane F n, ∑ u, G (onPlane w a,rowBase w u,w.2.1) := by
  rw [sum_comm]
  have e : (∑ u ∈ univ.erase a.2, ∑ w : Plane F n, G (onPlane w a,rowBase w u,w.2.1)) =
      ∑ _u ∈ univ.erase a.2, ∑ z, G z :=
    sum_congr rfl fun u hu => Equiv.sum_comp (planeEquiv a (ne_of_mem_erase hu)) G
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,nsmul_eq_mul,
    Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card F),Nat.cast_one] at e
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ =>
    sum_nonneg fun _ _ => nonneg _

theorem plane_lift (G : Plane F n → ℝ) (nonneg : ∀ z, 0 ≤ G z) :
    (Fintype.card F : ℝ)^2 * ((Fintype.card F : ℝ)-1) * (∑ z, G z) ≤
      ∑ w : Plane F n, ∑ a : F × F, ∑ u, G (onPlane w a,rowBase w u,w.2.1) := by
  rw [sum_comm (f := fun w a => ∑ u, G (onPlane w a,rowBase w u,w.2.1))]
  have e := sum_le_sum (s := univ) fun a _ => off_row G nonneg a
  rw [sum_const,card_univ,Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul,← mul_assoc,← pow_two] at e
  exact e

end General.Compressed.LineTest
