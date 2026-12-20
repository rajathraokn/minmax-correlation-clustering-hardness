import LineTensor

/-! Average over translations along each parametrized line. This
converts distance from line polynomials to the error of every fixed
interpolation check, without equivariance of the line replies. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] [DecidableEq F] {n d : ℕ}

omit [DecidableEq F] in
theorem low_mix (s : Fin (d+1) ↪ F) {p : F → F} (h : Low d p) (t : F) :
    p t = mix s (fun i => p (t+s i)) := by
  obtain ⟨P,hP,e⟩ := h
  have b := eval_basis_sum s (p := P.comp (C t + X))
    (by rw [add_comm,natDegree_comp,natDegree_X_add_C,mul_one]; exact hP) 0
  simpa only [mix,eval_comp,eval_add,eval_X,eval_C,add_zero,e] using b

theorem point_noise (s : Fin (d+1) ↪ F) (f : Vec F n → F)
    (x y : Vec F n) {p : F → F} (h : Low d p) (t : F) :
    defect s f (x+t • y) y ≤ miss (f (x+t • y)) (p t) +
      ∑ i, miss (f (x+(t+s i) • y)) (p (t+s i)) := by
  refine (miss_path _ (p t) _).trans (add_le_add le_rfl ?_)
  rw [low_mix s h t,show ∀ a b : F, miss a b = miss b a from fun a b => by simp [miss,eq_comm]]
  simp only [add_smul,← add_assoc]
  exact miss_bound _ _ (mix s)

variable [Fintype F]

theorem line_noise (s : Fin (d+1) ↪ F) (f : Vec F n → F)
    (x y : Vec F n) {p : F → F} (h : Low d p) :
    (∑ t : F, defect s f (x+t • y) y) ≤ ((d : ℝ)+2) *
      ∑ t : F, miss (f (x+t • y)) (p t) := by
  let G := fun t : F => miss (f (x+t • y)) (p t)
  have e (i) : ∑ t, G (t+s i) = ∑ t, G t := Equiv.sum_comp (Equiv.addRight (s i)) G
  have b : (∑ t : F, defect s f (x+t • y) y) ≤ ∑ t, (G t + ∑ i, G (t+s i)) :=
    sum_le_sum fun t _ => point_noise s f x y h t
  rw [sum_add_distrib,sum_comm (f := fun t i => G (t+s i))] at b
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at b
  exact b.trans_eq (by unfold G; ring)

def CloseLines (d : ℕ) (f : Vec F n → F) (δ : ℝ) :=
  ∃ p : Vec F n → Vec F n → F → F, (∀ x y, Low d (p x y)) ∧
    (∑ x, ∑ y, ∑ t : F, miss (f (x+t • y)) (p x y t)) ≤
      δ * (Fintype.card (Vec F n) : ℝ)^2 * Fintype.card F

theorem errors_le {f : Vec F n → F} {δ : ℝ} (close : CloseLines d f δ)
    (s : Fin (d+1) ↪ F) :
    errors s f ≤ (((d : ℝ)+2)*δ) * (Fintype.card (Vec F n) : ℝ)^2 := by
  obtain ⟨p,hp,cost⟩ := close
  have bound := sum_le_sum (s := univ) fun x _ =>
    sum_le_sum (s := univ) fun y _ => line_noise s f x y (hp x y)
  simp_rw [← mul_sum] at bound
  have e (t : F) : ∑ x, ∑ y, defect s f (x+t • y) y = errors s f := by
    unfold errors
    rw [sum_comm,sum_comm (f := fun x y => miss (f x) (predict s f x y))]
    exact sum_congr rfl fun y _ => Equiv.sum_comp (Equiv.addRight (t • y))
      (fun z => defect s f z y)
  rw [double_swap (fun x y t => defect s f (x+t • y) y)] at bound
  simp only [e,sum_const,card_univ,nsmul_eq_mul] at bound
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card F by positivity)
  exact (bound.trans (mul_le_mul_of_nonneg_left cost (by positivity))).trans_eq (by ring)

end General.Compressed.LineTest
