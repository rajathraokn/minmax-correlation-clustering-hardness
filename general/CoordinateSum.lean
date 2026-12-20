import Coordinate

/-! Scores of a view test written as finite sums over positions, the score of the
coordinate expansion, and completeness of the expansion. -/
namespace General.Compressed.ViewTest

variable {m : ℕ} (T : ViewTest m)

private theorem list_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

private theorem length_filter_range (n : ℕ) (b : ℕ → Bool) :
    (((List.range n).filter b).length : ℝ) =
      ∑ j ∈ Finset.range n, if b j = true then (1:ℝ) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, Nat.cast_add, ih,
      Finset.sum_range_succ]
    by_cases h : b n = true <;> simp [h]

private theorem sum_flatten (n k : ℕ) (hk : 0 < k) (f : ℕ → ℕ → ℝ) :
    ∑ u ∈ Finset.range (n * k), f (u / k) (u % k) =
      ∑ j ∈ Finset.range n, ∑ t ∈ Finset.range k, f j t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht := Finset.mem_range.mp ht
    have hd : (n * k + t) / k = n := by
      rw [Nat.mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hm : (n * k + t) % k = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hd, hm]

theorem score_eq (p v : ℕ → Cube m) :
  T.score p v = ∑ z ∈ T.positions, if T.proposed v z = p (T.atPos z) then (1:ℝ) else 0 := by
  unfold score positions
  rw [Finset.sum_product, Nat.cast_list_sum, List.map_map, list_range_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Function.comp, hits]
  rw [length_filter_range]
  simp only [decide_eq_true_eq, proposed, atPos]
  exact Finset.sum_congr rfl fun j _ => if_congr Iff.rfl rfl rfl

theorem expand_score (k : ℕ) (hk : 0 < k) (code : Cube m → ℕ → Cube m) (p v : ℕ → Cube m) :
  (T.expand k code).score p v =
   ∑ z ∈ T.positions, ∑ t ∈ Finset.range k,
     if code (T.proposed v z) t = p (Nat.pair (T.atPos z) t) then (1:ℝ) else 0 := by
  rw [score_eq]
  change ∑ z ∈ Finset.range T.tapes ×ˢ Finset.range (T.slots * k), _ =
    ∑ z ∈ Finset.range T.tapes ×ˢ Finset.range T.slots, _
  rw [Finset.sum_product, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact sum_flatten T.slots k hk (fun j t =>
    if code (T.answer i j (v i)) t = p (Nat.pair (T.query i j) t) then (1:ℝ) else 0)

theorem expand_yes (k : ℕ) (hk : 0 < k) (code : Cube m → ℕ → Cube m)
    (accept : ℕ → Point → Bool) (h : T.HasProof accept) : (T.expand k code).HasProof accept := by
  obtain ⟨p, v, hv, agree⟩ := h
  refine ⟨fun w => code (p (Nat.unpair w).1) (Nat.unpair w).2, v, hv, ?_⟩
  intro i hi u hu
  change code (T.answer i (u / k) (v i)) (u % k) =
    code (p (Nat.unpair (Nat.pair (T.query i (u / k)) (u % k))).1)
      (Nat.unpair (Nat.pair (T.query i (u / k)) (u % k))).2
  rw [Nat.unpair_pair, agree i hi (u / k) ((Nat.div_lt_iff_lt_mul hk).mpr hu)]

end General.Compressed.ViewTest

