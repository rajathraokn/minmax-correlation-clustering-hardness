import ProductGame

/-! Deterministic correlated rounding. For each seed, update both sides of
an optimal assignment at a common threshold. A finite sum over the gaps
between thresholds gives the overlap bound without measure theory. -/
namespace General.Compressed

private noncomputable def above (x t : ℝ) : ℝ := if t ≤ x then 1 else 0

/-- Assign each threshold the gap to its predecessor, starting from zero. -/
private theorem gaps (s : Finset ℝ) (nn : ∀ t ∈ s, 0 ≤ t) :
    ∃ d : ℝ → ℝ, (∀ t ∈ s, 0 ≤ d t) ∧
      (∀ x ∈ s, ∑ t ∈ s, d t * above x t = x) ∧
      (∀ y : ℝ, 0 ≤ y → (∀ x ∈ s, x ≤ y) → ∑ t ∈ s, d t ≤ y) := by
  induction s using Finset.induction_on_max with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s lt ih =>
    have ha : a ∉ s := fun ha => (lt a ha).false
    have pos := nn a (Finset.mem_insert_self _ _)
    obtain ⟨d,hd,level,total⟩ := ih (fun t ht => nn t (Finset.mem_insert_of_mem ht))
    let e := fun t => if t = a then a - ∑ u ∈ s, d u else d t
    have prev (t : ℝ) (h : t ∈ s) : e t = d t := ite_eq_right (lt t h).ne
    have mass : ∑ t ∈ insert a s, e t = a := by
      rw [Finset.sum_insert ha,Finset.sum_congr rfl prev]
      simp [e]
    refine ⟨e,?_,?_,fun y _ h => mass.le.trans (h a (Finset.mem_insert_self _ _))⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · simp only [e,ite_eq_left rfl]
        exact sub_nonneg.mpr (total _ pos (fun x hx => (lt x hx).le))
      · rw [prev t ht]
        exact hd t ht
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl|hx
      · refine Eq.trans (Finset.sum_congr rfl ?_) mass
        intro t ht
        have h : t ≤ x := (Finset.mem_insert.mp ht).elim Eq.le (fun ht => (lt _ ht).le)
        simp [above,h]
      · rw [Finset.sum_insert ha,show above x a = 0 from ite_eq_right (lt x hx).not_ge,mul_zero,
          zero_add]
        refine Eq.trans ?_ (level x hx)
        exact Finset.sum_congr rfl (fun t ht => by rw [prev t ht])

variable {I U A Ω : Type} [Fintype I]

private theorem integrate (u v x y : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (step : ∀ t, ∑ i, u i * above (min (x i) (y i)) t ≤
      ∑ i, v i * (above (x i) t + above (y i) t)) :
    ∑ i, u i * min (x i) (y i) ≤ ∑ i, v i * (x i + y i) := by
  let s := Finset.univ.image x ∪ Finset.univ.image y
  have xs (i) : x i ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
  have ys (i) : y i ∈ s := Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
  have ms (i) : min (x i) (y i) ∈ s := by rw [min_def]; split <;> [exact xs i; exact ys i]
  obtain ⟨d,hd,level,_⟩ := gaps s (by
    intro t ht
    rcases Finset.mem_union.mp ht with h|h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hx i
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact hy i)
  have h := Finset.sum_le_sum (s := s) (fun t ht => mul_le_mul_of_nonneg_left (step t) (hd t ht))
  simp only [Finset.mul_sum] at h
  rw [Finset.sum_comm,Finset.sum_comm (s := s)] at h
  have scale (c z : ℝ) (hz : z ∈ s) : ∑ t ∈ s, d t * (c * above z t) = c * z := by
    simp_rw [mul_left_comm _ c,← Finset.mul_sum,level z hz]
  convert h using 1
  · exact Finset.sum_congr rfl fun i _ => (scale _ _ (ms i)).symm
  · apply Finset.sum_congr rfl
    intro i _
    simp only [mul_add,Finset.sum_add_distrib,scale _ _ (xs i),scale _ _ (ys i)]

private def win (w : I → ℝ) (R : I → A → A → Prop) [∀ i, DecidableRel (R i)]
    (i : I) (a c : A) := w i * if R i a c then (1:ℝ) else 0

private theorem optimum [Nonempty A] (l r : I → U) (w : I → ℝ)
    (R : I → A → A → Prop) [∀ i, DecidableRel (R i)] :
    ∃ f g : U → A, ∀ h k : U → A, ∑ i, win w R i (h (l i)) (k (r i)) ≤
      ∑ i, win w R i (f (l i)) (g (r i)) := by
  classical
  let score (p : (U → A) × (U → A)) := ∑ i, win w R i (p.1 (l i)) (p.2 (r i))
  let value (pattern : I → Bool) := ∑ i, w i * if pattern i then (1:ℝ) else 0
  have fin : (Set.range score).Finite := by
    refine (Set.finite_range value).subset ?_
    rintro _ ⟨p,rfl⟩
    exact ⟨fun i => decide (R i (p.1 (l i)) (p.2 (r i))),by simp [value,score,win]⟩
  have ne : fin.toFinset.Nonempty := by
    obtain ⟨x,hx⟩ := Set.range_nonempty score
    exact ⟨x,fin.mem_toFinset.mpr hx⟩
  obtain ⟨x,hx,best⟩ := Finset.exists_max_image fin.toFinset id ne
  obtain ⟨⟨f,g⟩,rfl⟩ := fin.mem_toFinset.mp hx
  exact ⟨f,g,fun h k => best (score (h,k)) (fin.mem_toFinset.mpr ⟨_,rfl⟩)⟩

omit [Fintype I] in
private theorem win_nonneg {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (R : I → A → A → Prop) [∀ i, DecidableRel (R i)] (i : I) (a c : A) :
    0 ≤ win w R i a c :=
  mul_nonneg (hw i) (by split <;> simp)

omit [Fintype I] in
private theorem update {w : I → ℝ} (hw : ∀ i, 0 ≤ w i)
    (R : I → A → A → Prop) [∀ i, DecidableRel (R i)]
    (i : I) (a c f g : A) (x y t : ℝ) :
    win w R i a c * above (min x y) t + win w R i f g ≤
      win w R i (if t ≤ x then a else f) (if t ≤ y then c else g) +
        win w R i f g * (above x t + above y t) := by
  by_cases hx : t ≤ x <;> by_cases hy : t ≤ y <;>
    simp [above,le_min_iff,hx,hy,win_nonneg hw]
  have h := win_nonneg hw R i f g
  rw [mul_add,mul_one]
  exact le_add_of_nonneg_right h

/-- The expected matched overlap of arbitrary nonnegative seed weights is bounded
by twice their maximum marginal mass times the best deterministic score. -/
theorem seed_round [Fintype Ω] [Nonempty A] (l r : I → U) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (R : I → A → A → Prop) [∀ i, DecidableRel (R i)]
    (δ M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ f g : U → A,
      (∑ i, w i * (if R i (f (l i)) (g (r i)) then (1:ℝ) else 0)) ≤ δ)
    (p q : U → Ω → ℝ) (hp : ∀ u o, 0 ≤ p u o) (hq : ∀ u o, 0 ≤ q u o)
    (lp : ∀ u, ∑ o, p u o ≤ M) (lq : ∀ u, ∑ o, q u o ≤ M)
    (a c : U → Ω → A) :
    (∑ i, w i * ∑ o, if R i (a (l i) o) (c (r i) o) then
      min (p (l i) o) (q (r i) o) else 0) ≤ 2*M*δ := by
  obtain ⟨f,g,best⟩ := optimum l r w R
  let old := fun i => win w R i (f (l i)) (g (r i))
  let gain := fun i o => win w R i (a (l i) o) (c (r i) o)
  have one (o : Ω) :
      ∑ i, gain i o * min (p (l i) o) (q (r i) o) ≤
      ∑ i, old i * (p (l i) o + q (r i) o) := by
    refine integrate _ _ _ _ (fun i => hp _ _) (fun i => hq _ _) ?_
    intro t
    let h := fun u => if t ≤ p u o then a u o else f u
    let k := fun u => if t ≤ q u o then c u o else g u
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      update hw R i (a (l i) o) (c (r i) o) (f (l i)) (g (r i)) (p (l i) o) (q (r i) o) t)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at H
    exact le_of_add_le_add_right ((H.trans (add_le_add_left (best h k) _)).trans_eq (add_comm _ _))
  calc
    _ = ∑ o, ∑ i, gain i o * min (p (l i) o) (q (r i) o) := by
      rw [Finset.sum_comm (s := (Finset.univ : Finset Ω))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      simp [gain,win,mul_ite,ite_mul]
    _ ≤ ∑ o, ∑ i, old i * (p (l i) o + q (r i) o) := Finset.sum_le_sum fun o _ => one o
    _ ≤ (∑ i, old i) * (M+M) := by
      rw [Finset.sum_comm,Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (add_le_add (lp _) (lq _)) (win_nonneg hw _ _ _ _)
    _ ≤ δ * (M+M) := mul_le_mul_of_nonneg_right (bound f g) (add_nonneg hM hM)
    _ = _ := by ring

end General.Compressed
