import LineConsensus

/-! Force each interpolation identity everywhere. The surface
x + t y + s (u + t v) has uniform rows at every nonzero s and
uniform directions down all columns. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n d : ℕ}

noncomputable def defect (r : Fin (d+1) ↪ F) (f : Vec F n → F) (x y : Vec F n) :=
  miss (f x) (predict r f x y)

noncomputable def noise (r : Fin (d+1) ↪ F) (f g : Vec F n → F) (x y : Vec F n) :=
  miss (g x) (predict r f x y)

omit [DecidableEq F] in
theorem surface_swap (r s : Fin (d+1) ↪ F) (f : Vec F n → F) (x y u v : Vec F n) :
    mix r (fun i => predict s f (x + r i • u) (y + r i • v)) =
    mix s (fun j => predict r f (x + s j • y) (u + s j • v)) := by
  unfold predict
  rw [mix_swap r s (fun i j => f (x + r i • u + s j • (y + r i • v)))]
  have e (i j) : x + r i • u + s j • (y + r i • v) =
      x + s j • y + r i • (u + s j • v) := by
    rw [smul_add,smul_add,smul_comm (s j) (r i)]
    abel
  simp only [e]

theorem surface_bound (r s : Fin (d+1) ↪ F) (f g : Vec F n → F) (x y u v : Vec F n) :
    defect s g x y ≤ noise r f g x u +
      ((∑ i, defect s f (x + r i • u) (y + r i • v)) +
       (∑ j, noise r f g (x + s j • y) (u + s j • v))) := by
  refine (miss_path (g x) (predict r f x u) (predict s g x y)).trans (add_le_add le_rfl ?_)
  refine (miss_path _ (mix r (fun i => predict s f (x+r i • u) (y+r i • v))) _).trans
    (add_le_add (miss_bound _ _ (mix r)) ?_)
  rw [surface_swap,show ∀ a b : F, miss a b = miss b a from fun a b => by simp [miss,eq_comm]]
  exact miss_bound _ _ (mix s)

variable [Fintype F]

theorem row_mass (s : Fin (d+1) ↪ F) (f : Vec F n → F) (x y : Vec F n) (t : F) (ht : t ≠ 0) :
    (∑ u, ∑ v, defect s f (x + t • u) (y + t • v)) = errors s f := by
  have e (u : Vec F n) : ∑ v, defect s f (x+t • u) (y+t • v) =
      ∑ z, defect s f (x+t • u) z :=
    Equiv.sum_comp (pivot y t ht) (defect s f (x+t • u))
  simp_rw [e]
  exact Equiv.sum_comp (pivot x t ht) (fun w => ∑ z, defect s f w z)

theorem column_mass {r : Fin (d+1) ↪ F} {f g : Vec F n → F} {β : ℝ} (rel : Reliable r f g β)
    (x : Vec F n) (t : F) :
    (∑ u, ∑ v : Vec F n, noise r f g x (u + t • v)) ≤ β*(Fintype.card (Vec F n) : ℝ)^2 := by
  rw [sum_comm]
  have e (v : Vec F n) : ∑ u, noise r f g x (u + t • v) = ∑ z, noise r f g x z :=
    Equiv.sum_comp (Equiv.addRight (t • v)) (noise r f g x)
  simp_rw [e]
  rw [sum_const,card_univ,nsmul_eq_mul,pow_two,← mul_assoc,mul_comm (β * _)]
  exact mul_le_mul_of_nonneg_left (rel x) (by positivity)

theorem double_swap {X I : Type} [Fintype X] [Fintype I] (w : X → X → I → ℝ) :
    (∑ u, ∑ v, ∑ i, w u v i) = ∑ i, ∑ u, ∑ v, w u v i := by
  simp_rw [show ∀ u, (∑ v, ∑ i, w u v i) = ∑ i, ∑ v, w u v i from fun _ => sum_comm]
  rw [sum_comm]

theorem exact_identity {r : Fin (d+1) ↪ F} (hr : ∀ i, r i ≠ 0)
    {f g : Vec F n → F} {η β : ℝ} (rel : Reliable r f g β)
    (s : Fin (d+1) ↪ F) (small : β + ((d : ℝ)+1)*(η+β) < 1)
    (h : errors s f ≤ η * (Fintype.card (Vec F n) : ℝ)^2)
    (x y : Vec F n) : g x = predict s g x y := by
  let N := (Fintype.card (Vec F n) : ℝ)
  have first : (∑ u, ∑ _v : Vec F n, noise r f g x u) ≤ β*N^2 := by
    simpa only [zero_smul,add_zero] using column_mass rel x 0
  have rows : (∑ i, ∑ u, ∑ v, defect s f (x+r i • u) (y+r i • v)) ≤
      ((d : ℝ)+1) * (η*N^2) := by
    refine le_trans (sum_le_sum (s := univ) (fun i _ =>
      (row_mass s f x y (r i) (hr i)).trans_le h)) ?_
    simp [N]
  have cols : (∑ j, ∑ u, ∑ v, noise r f g (x+s j • y) (u+s j • v)) ≤
      ((d : ℝ)+1) * (β*N^2) := by
    refine le_trans (sum_le_sum (s := univ) (fun j _ => column_mass rel (x+s j • y) (s j))) ?_
    simp [N]
  have b := sum_le_sum (s := univ) fun u _ => sum_le_sum (s := univ) fun v _ =>
    surface_bound r s f g x y u v
  simp only [sum_add_distrib] at b
  rw [double_swap (fun u v i => defect s f (x+r i • u) (y+r i • v)),
      double_swap (fun u v j => noise r f g (x+s j • y) (u+s j • v))] at b
  have t := b.trans (add_le_add first (add_le_add rows cols))
  by_contra ne
  simp only [defect,miss,ne,ite_false,sum_const,card_univ,nsmul_eq_mul,mul_one] at t
  have pos : 0 < N := by unfold N; positivity
  change N*N ≤ _ at t
  linarith only [t,mul_lt_mul_of_pos_right small (pow_pos pos 2)]

end General.Compressed.LineTest
