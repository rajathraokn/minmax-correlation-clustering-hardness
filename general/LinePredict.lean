import LineRepair
import Mathlib.LinearAlgebra.Lagrange

/-! Interpolate from d+1 nonzero samples. A double interpolation over
two random directions can be evaluated in either order. The inner
checks are uniformly distributed even when the center is fixed. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] [DecidableEq F] {n d : ℕ}

noncomputable def miss (a b : F) : ℝ := if a = b then 0 else 1

omit [Field F] in
theorem miss_pos (a b : F) : 0 ≤ miss a b := by unfold miss; split <;> norm_num

omit [Field F] in
theorem miss_path (a b c : F) : miss a c ≤ miss a b + miss b c := by
  unfold miss
  split_ifs <;> norm_num
  grind

omit [Field F] in
theorem miss_bound {I : Type} [Fintype I] (u v : I → F) (G : (I → F) → F) :
    miss (G u) (G v) ≤ ∑ i, miss (u i) (v i) := by
  by_cases h : u = v
  · subst v; simp [miss]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine le_trans ?_ (single_le_sum (f := fun j => miss (u j) (v j))
    (fun _ _ => miss_pos _ _) (mem_univ i))
  simp only [miss,hi,ite_false]
  split <;> norm_num

noncomputable def mix (r : Fin (d+1) ↪ F) (u : Fin (d+1) → F) :=
  ∑ i, (Lagrange.basis univ r i).eval 0 * u i

noncomputable def predict (r : Fin (d+1) ↪ F) (f : Vec F n → F) (x y : Vec F n) :=
  mix r (fun i => f (x + r i • y))

omit [DecidableEq F] in
theorem mix_swap (r s : Fin (d+1) ↪ F) (u : Fin (d+1) → Fin (d+1) → F) :
    mix r (fun i => mix s (u i)) = mix s (fun j => mix r (fun i => u i j)) := by
  simp only [mix,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => mul_left_comm _ _ _

omit [DecidableEq F] in
theorem predict_swap (r : Fin (d+1) ↪ F) (f : Vec F n → F) (x y z : Vec F n) :
    predict r (fun w => predict r f w z) x y =
      predict r (fun w => predict r f w y) x z := by
  unfold predict
  rw [mix_swap r r (fun i j => f (x + r i • y + r j • z))]
  simp only [add_right_comm x]

theorem predict_compare (r : Fin (d+1) ↪ F) (f : Vec F n → F) (x y z : Vec F n) :
    miss (predict r f x y) (predict r f x z) ≤
      (∑ i, miss (f (x+r i • y)) (predict r f (x+r i • y) z)) +
      (∑ i, miss (f (x+r i • z)) (predict r f (x+r i • z) y)) := by
  refine (miss_path _ (predict r (fun w => predict r f w z) x y) _).trans
    (add_le_add (miss_bound _ _ (mix r)) ?_)
  rw [predict_swap,show ∀ a b : F, miss a b = miss b a from
    fun a b => by simp [miss,eq_comm]]
  exact miss_bound _ _ (mix r)

variable [Fintype F]

noncomputable def errors (r : Fin (d+1) ↪ F) (f : Vec F n → F) :=
  ∑ x, ∑ y, miss (f x) (predict r f x y)

theorem predict_pairs (r : Fin (d+1) ↪ F) (hr : ∀ i, r i ≠ 0)
    (f : Vec F n → F) (x : Vec F n) :
    ∑ y, ∑ z, miss (predict r f x y) (predict r f x z) ≤
      2 * ((d : ℝ)+1) * errors r f := by
  let W := fun y z => ∑ i, miss (f (x+r i • y)) (predict r f (x+r i • y) z)
  have e : ∑ y, ∑ z, W y z = ((d : ℝ)+1) * errors r f := by
    have one (i : Fin (d+1)) :
        ∑ y, ∑ z, miss (f (x+r i • y)) (predict r f (x+r i • y) z) = errors r f :=
      Equiv.sum_comp (pivot x (r i) (hr i)) (fun w => ∑ z, miss (f w) (predict r f w z))
    unfold W
    simp_rw [show ∀ y, (∑ z, ∑ i, miss (f (x+r i • y)) (predict r f (x+r i • y) z)) =
      ∑ i, ∑ z, miss (f (x+r i • y)) (predict r f (x+r i • y) z) from fun _ => sum_comm]
    rw [sum_comm]
    simp [one]
  have h : ∑ y, ∑ z, miss (predict r f x y) (predict r f x z) ≤ ∑ y, ∑ z, (W y z + W z y) :=
    sum_le_sum fun y _ => sum_le_sum fun z _ => predict_compare r f x y z
  simp only [sum_add_distrib] at h
  rw [show (∑ y, ∑ z, W z y) = ∑ z, ∑ y, W z y from sum_comm,e] at h
  linarith

end General.Compressed.LineTest
