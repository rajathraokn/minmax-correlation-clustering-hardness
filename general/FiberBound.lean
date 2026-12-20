import Coordinate

/-! Local alphabet reduction: a fixed tuple of answers agrees with the
codewords of the labels at a proof location on few coordinates beyond the
most popular label. -/
namespace General.Compressed

open Finset

/-- Version with an abstract `[0,1]`-valued agreement weight `f`, where two
locations with different labels can both agree at a coordinate only when their
codewords agree there. -/
private theorem fiber_bound_aux {E B D : Type} [DecidableEq B] [DecidableEq D]
    (s : Finset E) (a : E → B) (f : E → ℕ → ℝ) (k : ℕ) (code : B → ℕ → D)
    {η : ℝ} (hn : 0 ≤ η) (hd : Separated k code η)
    (b : B) (best : ∀ c : B, (s.filter fun i => a i = c).card ≤ (s.filter fun i => a i = b).card)
    (h0 : ∀ i t, 0 ≤ f i t) (h1 : ∀ i t, f i t ≤ 1)
    (hp : ∀ i j t, a j ≠ a i →
      f i t * f j t ≤ if code (a i) t = code (a j) t then (1:ℝ) else 0) :
    (∑ i ∈ s, ∑ t ∈ range k, f i t) ≤
      k * (((s.filter fun i => a i = b).card : ℝ) + η * s.card) := by
  set M : ℝ := ((s.filter fun i => a i = b).card : ℝ) with hM
  set n : ℝ := (s.card : ℝ) with hn'
  have hM0 : 0 ≤ M := Nat.cast_nonneg _
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hfib : ∀ i ∈ s, ((s.filter fun j => a j = a i).card : ℝ) ≤ M :=
    fun i _ => by rw [hM]; exact_mod_cast best (a i)
  rw [Finset.sum_comm]
  set S : ℝ := ∑ t ∈ range k, ∑ i ∈ s, f i t with hS
  have hS0 : 0 ≤ S := sum_nonneg fun t _ => sum_nonneg fun i _ => h0 i t
  have hsq : ∑ t ∈ range k, (∑ i ∈ s, f i t) ^ 2 ≤ M * S + η ^ 2 * k * n ^ 2 := by
    calc ∑ t ∈ range k, (∑ i ∈ s, f i t) ^ 2
        = ∑ t ∈ range k, ∑ i ∈ s, ∑ j ∈ s, f i t * f j t := by
          refine sum_congr rfl fun t _ => ?_
          rw [sq, sum_mul_sum]
      _ ≤ ∑ t ∈ range k, ∑ i ∈ s, ∑ j ∈ s,
            ((if a j = a i then f i t else 0) +
              (if a j = a i then 0 else if code (a i) t = code (a j) t then (1:ℝ) else 0)) := by
          refine sum_le_sum fun t _ => sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          by_cases h : a j = a i
          · simp only [h, ite_true, add_zero]
            exact mul_le_of_le_one_right (h0 i t) (h1 j t)
          · simp only [h, ite_false, zero_add]
            exact hp i j t h
      _ = ∑ t ∈ range k, ∑ i ∈ s, ((s.filter fun j => a j = a i).card : ℝ) * f i t +
            ∑ i ∈ s, ∑ j ∈ s, (if a j = a i then 0 else
              (((range k).filter fun t => code (a i) t = code (a j) t).card : ℝ)) := by
          simp only [sum_add_distrib]
          congr 1
          · refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
            rw [← sum_filter, sum_const, nsmul_eq_mul]
          · rw [sum_comm]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_comm]
            refine sum_congr rfl fun j _ => ?_
            by_cases h : a j = a i
            · simp [h]
            · simp only [h, ite_false]
              rw [sum_boole]
      _ ≤ ∑ t ∈ range k, ∑ i ∈ s, M * f i t + ∑ i ∈ s, ∑ j ∈ s, η ^ 2 * k := by
          refine add_le_add (sum_le_sum fun t _ => sum_le_sum fun i hi => ?_)
            (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_)
          · exact mul_le_mul_of_nonneg_right (hfib i hi) (h0 i t)
          · by_cases h : a j = a i
            · simp only [h, ite_true]
              positivity
            · simp only [h, ite_false]
              exact hd (a i) (a j) (Ne.symm h)
      _ = M * S + η ^ 2 * k * n ^ 2 := by
          simp only [← mul_sum, sum_const, nsmul_eq_mul, hS, hn']
          ring
  have cs : S ^ 2 ≤ k * ∑ t ∈ range k, (∑ i ∈ s, f i t) ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := range k) (f := fun t => ∑ i ∈ s, f i t)
    simpa [hS] using this
  by_contra hlt'
  have hlt := not_le.mp hlt'
  set d := S - k * (M + η * n) with hdd
  have hd0 : 0 < d := by rw [hdd]; linarith
  have e1 : 0 ≤ (k : ℝ) * k * M * η * n := by positivity
  have e2 : 0 ≤ d * (k * M + 2 * k * η * n) := by
    apply mul_nonneg hd0.le; positivity
  have e3 : 0 < d * d := mul_pos hd0 hd0
  have hS' : S = d + k * (M + η * n) := by rw [hdd]; ring
  have key : S ^ 2 ≤ k * M * S + η ^ 2 * k ^ 2 * n ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hsq hk0]
  rw [hS'] at key
  nlinarith

theorem fiber_bound {E B D : Type} [DecidableEq B] [DecidableEq D]
    (s : Finset E) (a : E → B) (r : ℕ → D) (k : ℕ) (code : B → ℕ → D)
    {η : ℝ} (hn : 0 ≤ η) (hd : Separated k code η)
    (b : B) (best : ∀ c : B, (s.filter fun i => a i = c).card ≤ (s.filter fun i => a i = b).card) :
    (∑ i ∈ s, ∑ t ∈ Finset.range k, if code (a i) t = r t then (1:ℝ) else 0) ≤
      k * (((s.filter fun i => a i = b).card : ℝ) + η * s.card) := by
  refine fiber_bound_aux s a (fun i t => if code (a i) t = r t then (1:ℝ) else 0) k code hn hd b
    best (fun i t => by split <;> norm_num) (fun i t => by split <;> norm_num) ?_
  intro i j t _
  by_cases h1 : code (a i) t = r t
  · by_cases h2 : code (a j) t = r t
    · simp [h1, h2]
    · simp only [h2, ite_false, mul_zero]
      split <;> norm_num
  · simp only [h1, ite_false, zero_mul]
    split <;> norm_num

end General.Compressed

