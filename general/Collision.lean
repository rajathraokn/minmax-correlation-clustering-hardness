import Pairing

/-! Classical value versus collisions. Group by the right endpoint and
count edge positions, including repeated positions with the same endpoints. -/
namespace General.Compressed

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded

variable {A B E : Type} [Fintype E] [DecidableEq B]

private def ends (e : E → Arc A B) :=
  Finset.univ.image fun i => (e i).dst

private def fiberAt (e : E → Arc A B) (y : ℕ) :=
  Finset.univ.filter fun i => (e i).dst = y

private def out (e : E → Arc A B) (f : ℕ → A) (i : E) :=
  (e i).constraint (f (e i).src)

private def hits (e : E → Arc A B) (f : ℕ → A) (y : ℕ) (b : B) : ℝ :=
  ∑ i ∈ fiberAt e y, if out e f i = b then (1:ℝ) else 0

omit [DecidableEq B] in
private theorem group_sum (e : E → Arc A B) (z : E → ℝ) :
    ∑ y ∈ ends e, ∑ i ∈ fiberAt e y, z i = ∑ i, z i :=
  Finset.sum_fiberwise_of_maps_to (g := fun i => (e i).dst)
    (fun _ hi => Finset.mem_image_of_mem (fun i => (e i).dst) hi) z

omit [DecidableEq B] in
private theorem sum_freq (e : E → Arc A B) :
    ∑ y ∈ ends e, freq e y = (Fintype.card E : ℝ) := by
  simpa [freq,fiberAt] using group_sum e (fun _ => 1)

omit [DecidableEq B] in
private theorem pos_freq (e : E → Arc A B) : ∀ y ∈ ends e, 0 < freq e y := by
  intro y hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  exact freq_pos e i

private theorem sum_hits (e : E → Arc A B) (f : ℕ → A) (r : ℕ → B) :
    ∑ y ∈ ends e, hits e f y (r y) =
      ((Finset.univ.filter fun i => out e f i = r (e i).dst).card : ℝ) := by
  rw [← Finset.sum_boole,← group_sum e]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

private theorem group_collision (e : E → Arc A B) (f g : ℕ → A) :
    collision e f g = (∑ y ∈ ends e,
      (∑ i ∈ fiberAt e y, hits e g y (out e f i)) / freq e y) / (Fintype.card E : ℝ) := by
  rw [collision,Fintype.sum_prod_type,← group_sum e,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hits,fiberAt,Finset.sum_filter,Finset.sum_div,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [weight,(Finset.mem_filter.mp hi).2,out,coeff]
  by_cases h : (e j).dst = y
  · rw [h]
    simp only [ite_true,eq_comm (a := (e j).constraint _)]
    ring
  · simp [h,Ne.symm h]

private theorem hits_sq (e : E → Arc A B) (f : ℕ → A) (y : ℕ) (b : B) :
    (hits e f y b)^2 ≤ ∑ i ∈ fiberAt e y, hits e f y (out e f i) := by
  rw [pow_two]
  nth_rw 1 [hits]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases h : out e f i = b
  · simp [h]
  · simp only [h,↓reduceIte,zero_mul,hits]
    exact Finset.sum_nonneg fun _ _ => by split <;> norm_num

variable [Nonempty A] [Nonempty B]

omit [Nonempty A] in
/-- A collision cannot beat a best response on the right, even when
the two sides of the collision use different left strategies. -/
theorem collision_le_value (G : Graph (A → B)) (f g : ℕ → A) :
    collision G.edges.get f g ≤ 1 - (G.toGraph projectionEval).unsatVal := by
  let e := G.edges.get
  let labels := insert (Classical.arbitrary B) (Finset.univ.image (out e f))
  choose r _ best using fun y => Finset.exists_max_image labels (hits e g y)
    (Finset.insert_nonempty _ _)
  rw [group_collision,Fintype.card_fin]
  by_cases hempty : G.edges = []
  · rw [show (G.edges.length : ℝ) = 0 by simp [hempty],div_zero]
    exact sub_nonneg.mpr (ConstraintGraph.unsatVal_le_one _)
  have size := Nat.cast_pos (α := ℝ) |>.mpr (List.length_pos_iff.mpr hempty)
  apply (div_le_iff₀ size).mpr
  rw [mul_comm]
  apply le_trans _ (card_filter_satisfies_le_mul_one_sub_unsatVal G g r)
  change _ ≤ ((Finset.univ.filter fun i => out e g i = r (e i).dst).card : ℝ)
  rw [← sum_hits]
  refine Finset.sum_le_sum fun y hy => (div_le_iff₀ (pos_freq e _ hy)).mpr ?_
  calc
    _ ≤ ∑ _ ∈ fiberAt e y, hits e g y (r y) := Finset.sum_le_sum fun i _ =>
      best y _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,mul_comm]; rfl

omit [Nonempty A] [Nonempty B] in
private theorem counted (G : Graph (A → B)) (σ : ℕ → A × B) :
    (∑ y ∈ ends G.edges.get, hits G.edges.get (Prod.fst ∘ σ) y (σ y).2) =
      (G.edges.length : ℝ) * (1 - (G.toGraph projectionEval).unsatFrac σ) := by
  let e := G.edges.get
  rw [sum_hits (r := fun y => (σ y).2),mul_sub,mul_one]
  let P (i : Fin G.edges.length) := out e (Prod.fst ∘ σ) i = (σ (e i).dst).2
  have comp : (G.toGraph projectionEval).unsatEdges σ =
      Finset.univ.filter fun i => ¬P i := by
    ext i
    rw [Finset.mem_filter,ConstraintGraph.mem_unsatEdges,satisfies_toGraph_projectionEval_iff,
      and_iff_right (Finset.mem_univ _)]
    rfl
  have frac := (G.toGraph projectionEval).card_mul_unsatFrac σ
  rw [comp,Fintype.card_fin] at frac
  rw [frac,eq_sub_iff_add_eq]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) P
  rw [Finset.card_fin] at h
  exact_mod_cast h

/-- A common left strategy achieves collision at least classical value
squared, by weighted Cauchy–Schwarz over nonempty right fibers. -/
theorem value_sq_le_collision (G : Graph (A → B)) (ne : G.edges ≠ []) :
    ∃ f : ℕ → A, (1 - (G.toGraph projectionEval).unsatVal)^2 ≤ collision G.edges.get f f := by
  obtain ⟨σ,hσ⟩ := (G.toGraph projectionEval).exists_unsatFrac_eq_unsatVal
  let e := G.edges.get
  let f := Prod.fst ∘ σ
  refine ⟨f,?_⟩
  have size : 0 < (G.edges.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_iff.mpr ne)
  have cs := Finset.sq_sum_div_le_sum_sq_div (ends e)
    (fun y => hits e f y (σ y).2) (pos_freq e)
  rw [sum_freq,Fintype.card_fin,counted G σ,hσ] at cs
  rw [group_collision,Fintype.card_fin,le_div_iff₀ size]
  apply le_trans _ (cs.trans (Finset.sum_le_sum (g :=
    fun y => (∑ i ∈ fiberAt e y, hits e f y (out e f i)) / freq e y)
      (fun y hy => div_le_div_of_nonneg_right (hits_sq _ _ _ _) (pos_freq e y hy).le)))
  exact le_of_eq (by field_simp)

end General.Compressed
