import Coordinate

/-! Aggregate a per-location bound over the distinct proof locations.
All cardinalities count query occurrences. -/
namespace General.Compressed

open Finset

theorem aggregate_fibers {E B : Type} [DecidableEq B] [Nonempty B] [Fintype B]
    (s : Finset E) (loc : E → ℕ) (a : E → B) (w : E → ℝ) (k : ℕ) (η : ℝ)
    (bound : ∀ y : ℕ, let f := s.filter (fun i => loc i = y)
      ∀ b : B, (∀ c : B, (f.filter fun i => a i = c).card ≤ (f.filter fun i => a i = b).card) →
        ∑ i ∈ f, w i ≤ k * (((f.filter fun i => a i = b).card : ℝ) + η * f.card)) :
    ∃ p : ℕ → B, ∑ i ∈ s, w i ≤ k *
      ((∑ i ∈ s, if a i = p (loc i) then (1:ℝ) else 0) + η * s.card) := by
  let f (y : ℕ) := s.filter fun i => loc i = y
  let hits (y : ℕ) (b : B) := ((f y).filter fun i => a i = b).card
  choose p _ best using fun y => Finset.exists_max_image Finset.univ (hits y)
    (Finset.univ_nonempty (α := B))
  have group (g : E → ℝ) : ∑ y ∈ s.image loc, ∑ i ∈ f y, g i = ∑ i ∈ s, g i :=
    sum_fiberwise_of_maps_to (g := loc) (fun _ hi => mem_image_of_mem loc hi) g
  have count : (s.card : ℝ) = ∑ i ∈ s, (1:ℝ) := by simp
  refine ⟨p,?_⟩
  rw [count,← group,← group (fun i => if a i = p (loc i) then (1:ℝ) else 0),
    ← group (fun _ => 1),mul_sum,← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro y _
  refine (bound y (p y) (fun c => best y c (mem_univ c))).trans (le_of_eq ?_)
  have eq : ∑ i ∈ f y, (if a i = p (loc i) then (1:ℝ) else 0) = (hits y (p y) : ℝ) := by
    unfold hits
    rw [← sum_boole]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  rw [eq]
  simp [hits,f]

end General.Compressed
