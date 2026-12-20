import ProductGame

/-! Best responses for a weighted bipartite game with a shared seed.
Only the set of endpoints that occur in the edge list must be finite.
No normalization of the two arrays or sign condition on the edge weights
is required. -/

namespace General.Compressed

open Finset

variable {U A I Ω : Type} [Fintype I] [Fintype Ω] [Fintype A] [Nonempty A]

private theorem best_response (l : I → U) (w : I → ℝ)
    (p : U → Ω → A → ℝ) (hp : ∀ u o a, 0 ≤ p u o a) (score : I → Ω → A → ℝ) :
    ∃ f : U → Ω → A,
      (∑ i, w i * ∑ o, ∑ a, p (l i) o a * score i o a) ≤
        ∑ i, w i * ∑ o, (∑ a, p (l i) o a) * score i o (f (l i) o) := by
  classical
  let gain (u : U) (o : Ω) (a : A) := ∑ i with l i = u, w i * score i o a
  choose f _ hf using fun u o => exists_max_image univ (gain u o) univ_nonempty
  have regroup (v : U → Ω → A → A) :
      (∑ i, w i * ∑ o, ∑ a, p (l i) o a * score i o (v (l i) o a)) =
        ∑ u ∈ univ.image l, ∑ o, ∑ a, p u o a * gain u o (v u o a) := by
    have cover : ∀ i ∈ univ, l i ∈ univ.image l := fun i hi => mem_image_of_mem l hi
    rw [← sum_fiberwise_of_maps_to cover]
    apply sum_congr rfl
    intro u _
    simp only [gain,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro o _
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2,mul_left_comm]
  refine ⟨f,?_⟩
  have left := regroup (fun _ _ a => a)
  have right := regroup (fun u o _ => f u o)
  conv_rhs => simp only [sum_mul]
  rw [left,right]
  exact sum_le_sum fun u _ => sum_le_sum fun o _ => sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (hf u o a (mem_univ _)) (hp u o a)

/-- Concentrate each array on a single label at every vertex and seed,
preserving its mass and weakly improving the weighted objective. -/
theorem seed_purify (l r : I → U) (w : I → ℝ)
    (R : I → A → A → Prop) [∀ i, DecidableRel (R i)]
    (p q : U → Ω → A → ℝ)
    (hp : ∀ u o a, 0 ≤ p u o a) (hq : ∀ u o a, 0 ≤ q u o a) :
    ∃ f g : U → Ω → A,
      (∑ i, w i * ∑ o, ∑ a, ∑ c, if R i a c then p (l i) o a * q (r i) o c else 0) ≤
      ∑ i, w i * ∑ o, if R i (f (l i) o) (g (r i) o)
        then (∑ a, p (l i) o a) * (∑ c, q (r i) o c) else 0 := by
  obtain ⟨f,hf⟩ := best_response l w p hp
    (fun i o a => ∑ c, if R i a c then q (r i) o c else 0)
  obtain ⟨g,hg⟩ := best_response r w q hq
    (fun i o c => if R i (f (l i) o) c then ∑ a, p (l i) o a else 0)
  refine ⟨f,g,?_⟩
  simp only [mul_sum,mul_ite,mul_zero,mul_comm] at hf hg ⊢
  exact hf.trans hg

end General.Compressed
