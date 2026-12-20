import LineFiber

/-! A weak point versus geometric line theorem suffices. Center the
score before maximizing it. This avoids any division by the number of
geometric lines, including when n = 0. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def moving (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :=
  univ.filter (fun v : Seeds F n => v.2 ≠ 0)

def support (v : Seeds F n) := Set.range (line v)

open Classical in
noncomputable def lines (F : Type) [Field F] [Fintype F] [DecidableEq F] (n : ℕ) :=
  (moving F n).image support

/-- One parametrization and one reply per geometric line. -/
def Geometric (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ)
    (τ δ : ℝ) : Prop :=
  ∀ (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n) (p : Set (Vec F n) → F → F),
    (∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L) →
    (∀ L ∈ lines F n, Low d (p L)) →
    δ * (lines F n).card * Fintype.card F <
      ∑ L ∈ lines F n, ∑ z, hit (f (line (v L) z)) (p L z) →
    ∃ g ∈ code F n d, 2 * (τ * Fintype.card (Vec F n)) ≤ score f g

theorem zero_charge (M : Seeds F n → ℝ) (b : ℝ) (h : ∀ x, M (x,0) ≤ b) :
    ∑ v, M v ≤ (∑ v ∈ moving F n, M v) + Fintype.card (Vec F n) * b := by
  rw [← sum_filter_add_sum_filter_not univ (fun v : Seeds F n => v.2 ≠ 0) M]
  apply add_le_add le_rfl
  simp only [not_not,sum_filter,Fintype.sum_prod_type]
  calc _ = ∑ x : Vec F n, M (x,0) := by simp
       _ ≤ ∑ _x : Vec F n, b := sum_le_sum (fun x _ => h x)
       _ = _ := by simp

theorem weak_of_geometric {τ δ : ℝ} (hd : 0 ≤ δ) (test : Geometric F n d τ δ) :
    Weak (code F n d) line (Low d) τ
      (δ * Fintype.card (Seeds F n) * Fintype.card F +
        Fintype.card (Vec F n) * (Fintype.card F : ℝ)) := by
  classical
  intro f p hp hi
  let M (v : Seeds F n) := (∑ z, hit (f (line v z)) (p v z)) - δ * Fintype.card F
  have pos : 0 < ∑ v ∈ moving F n, M v := by
    have h := zero_charge M (Fintype.card F) (by
      intro x
      refine sub_le_self _ (by positivity) |>.trans ?_
      calc _ ≤ ∑ _z : F, (1 : ℝ) := sum_le_sum (fun z _ => by unfold hit; split <;> norm_num)
           _ = _ := by simp)
    simp only [M,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at h ⊢
    linarith
  obtain ⟨v,hv,hm⟩ := sum_le_card_mul_sum_max (moving F n) M support
    (Fintype.card F * (Fintype.card F - 1)) (by
      intro L hL
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hL
      rw [moving,filter_filter]
      exact card_same_support w (mem_filter.mp hw).2)
  have plus : 0 < ∑ L ∈ lines F n, M (v L) := by
    by_contra! h
    exact (pos.trans_le hm).not_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
  apply test f v (fun L => p (v L)) hv (fun _ _ => hp _)
  simp only [M,sum_sub_distrib,sum_const,nsmul_eq_mul] at plus
  linarith

end General.Compressed.LineTest
