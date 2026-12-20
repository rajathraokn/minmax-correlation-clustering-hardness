import LinePredict

/-! Small average interpolation error implies a uniformly predictable
word. Choose one row with at most the average pairwise disagreement. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def Reliable (r : Fin (d+1) ↪ F) (f g : Vec F n → F) (β : ℝ) :=
  ∀ x, (∑ z, miss (g x) (predict r f x z)) ≤ β * Fintype.card (Vec F n)

theorem consensus (r : Fin (d+1) ↪ F) (hr : ∀ i, r i ≠ 0) (f : Vec F n → F)
    {η : ℝ} (h : errors r f ≤ η * (Fintype.card (Vec F n) : ℝ)^2) :
    ∃ g, Reliable r f g (2*((d : ℝ)+1)*η) := by
  let β := 2*((d : ℝ)+1)*η
  let N := (Fintype.card (Vec F n) : ℝ)
  have he (x : Vec F n) : ∃ a : F, ∑ z, miss a (predict r f x z) ≤ β*N := by
    have e : ∑ y, ∑ z, miss (predict r f x y) (predict r f x z) ≤
        ∑ _y : Vec F n, β*N := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      refine (predict_pairs r hr f x).trans ((mul_le_mul_of_nonneg_left h
        (by positivity : 0 ≤ 2*((d : ℝ)+1))).trans_eq ?_)
      unfold β N
      ring
    obtain ⟨y,_,hy⟩ := exists_le_of_sum_le univ_nonempty e
    exact ⟨predict r f x y,hy⟩
  choose g hg using he
  exact ⟨g,hg⟩

theorem consensus_close {r : Fin (d+1) ↪ F} {f g : Vec F n → F} {η β : ℝ}
    (h : errors r f ≤ η * (Fintype.card (Vec F n) : ℝ)^2) (rel : Reliable r f g β) :
    (1-(η+β)) * Fintype.card (Vec F n) ≤ score f g := by
  let N := (Fintype.card (Vec F n) : ℝ)
  have bound (x : Vec F n) : N * (1-hit (f x) (g x)) ≤
      (∑ z, miss (f x) (predict r f x z)) + β*N := by
    have e : ∑ _z : Vec F n, (1-hit (f x) (g x)) ≤
        ∑ z, (miss (f x) (predict r f x z) + miss (g x) (predict r f x z)) := by
      refine sum_le_sum fun z _ => ?_
      have t := miss_path (f x) (predict r f x z) (g x)
      rw [show 1-hit (f x) (g x) = miss (f x) (g x) by simp [hit,miss]; split <;> simp]
      exact t.trans_eq (by rw [show miss (predict r f x z) (g x) =
        miss (g x) (predict r f x z) by simp [miss,eq_comm]])
    rw [sum_const,card_univ,nsmul_eq_mul,sum_add_distrib] at e
    exact e.trans (add_le_add le_rfl (rel x))
  have b := sum_le_sum (s := univ) (fun x _ => bound x)
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_add_distrib,
    sum_const,card_univ,nsmul_eq_mul] at b
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card (Vec F n) by positivity)
  unfold score
  unfold errors at h
  unfold N at b
  linarith only [b,h]

end General.Compressed.LineTest
