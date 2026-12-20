import PlaneCertificate

/-! Interpolate the graph of any function by counting cubic boxes
of coefficients. No rank computation or field extension is needed. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

open Polynomial
abbrev Box (m : ℕ) := Fin m × Fin m × Fin m

def graphEval {m : ℕ} (h : F × F → F) (c : Box m → F) (p : F × F) :=
  ∑ e, c e * (p.1 ^ (e.1 : ℕ) * p.2 ^ (e.2.1 : ℕ) * h p ^ (e.2.2 : ℕ))

omit [DecidableEq F] in
theorem box_kernel {m : ℕ} (h : F × F → F) (size : Fintype.card F ^ 2 < m ^ 3) :
    ∃ c : Box m → F, c ≠ 0 ∧ ∀ p, graphEval h c p = 0 := by
  have large : Fintype.card (F × F → F) < Fintype.card (Box m → F) := by
    simp only [Box,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
    rw [← pow_two,← mul_assoc,← pow_two,← pow_succ]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card size
  obtain ⟨u,v,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt (graphEval h) large
  refine ⟨u-v,sub_ne_zero.mpr ne,fun p => ?_⟩
  have eq := congrFun e p
  simpa only [graphEval,Pi.sub_apply,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr eq

omit [Fintype F] [DecidableEq F] in
theorem box_weight {m : ℕ} (e : Box m) :
    (e.1 : ℕ) + (e.2.1 : ℕ) + d*(e.2.2 : ℕ) ≤ (d+2)*m := by
  have := Nat.mul_le_mul_left d e.2.2.isLt.le
  rw [Nat.add_mul]
  omega

omit [DecidableEq F] in
theorem series_unique {m : ℕ} (size : m < Fintype.card F) (a : Fin m → F)
    (h : ∀ x : F, ∑ i, a i * x ^ (i : ℕ) = 0) : ∀ i, a i = 0 := by
  let P := ∑ i : Fin m, monomial (i:ℕ) (a i)
  have deg : P.natDegree ≤ m := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    unfold P
    rw [finsetSum_coeff]
    exact sum_eq_zero fun i _ => coeff_eq_zero_of_natDegree_lt
      ((natDegree_monomial_le _).trans_lt (i.isLt.trans hk))
  have ev (x : F) : P.eval x = 0 := by simpa [P,eval_finsetSum,eval_monomial] using h x
  have zero : P = 0 := by
    by_contra ne
    have r := root_count id Function.injective_id P ne (fun _ => True) (fun x _ => ev x)
    simp only [filter_true,card_univ] at r
    exact size.not_ge (r.trans deg)
  intro i
  have eq := congrArg (fun Q : F[X] => Q.coeff i.val) zero
  simp only [P,finsetSum_coeff,coeff_monomial,coeff_zero] at eq
  rw [sum_eq_single i] at eq
  · simpa using eq
  · intro j _ ne
    simp [Ne.symm (Fin.val_ne_of_ne ne)]
  · simp

def sliceValue {m : ℕ} (c : Box m → F) (k : Fin m) (p : F × F) :=
  ∑ i : Fin m, ∑ j : Fin m, c (i,j,k) * (p.1 ^ (i : ℕ) * p.2 ^ (j : ℕ))

omit [DecidableEq F] in
theorem slice_nonzero {m : ℕ} (size : m < Fintype.card F) (c : Box m → F) (ne : c ≠ 0) :
    ∃ k p, sliceValue c k p ≠ 0 := by
  by_contra! h
  apply ne
  funext e
  obtain ⟨i,j,k⟩ := e
  change c (i,j,k) = 0
  refine series_unique size (fun u => c (i,u,k)) ?_ j
  intro y
  refine series_unique size (fun v => ∑ u : Fin m, c (v,u,k) * y ^ (u:ℕ)) ?_ i
  intro x
  refine Eq.trans ?_ (h k (x,y))
  simp only [sliceValue,sum_mul]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring

omit [Fintype F] [DecidableEq F] in
theorem graph_slices {m : ℕ} (h : F × F → F) (c : Box m → F) (p : F × F) :
    graphEval h c p = ∑ k : Fin m, sliceValue c k p * h p ^ (k : ℕ) := by
  simp only [graphEval,Box,Fintype.sum_prod_type,sliceValue,sum_mul,mul_assoc]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

end General.Compressed.LineTest
