import PlaneJets

namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

variable {h : F × F → F} {M : ℕ} (J : Jets h d M)
    (P : F → F → F → F) (hp : ∀ z y, Low d (P z y)) {ε : ℝ}

def Consistent (J : Jets h d M) (P : F → F → F → F) (ε : ℝ)
    (z y : F) (B : Finset F) :=
  ∀ s ∉ B, ε*Fintype.card F ≤ score (slopeWord h z y) (P z y) →
    ∃ j, FirstNonzero (fun i => restrictJet J.U z y (P z y) i s) (j+1) ∧
      ∀ r, restrictJet J.U z y (P z y) j r = 0

include hp in
theorem Jets.drop_slope (small : (M : ℝ) < ε*Fintype.card F) (z : F) :
    ∃ B : F → Finset F, (∀ y, Consistent J P ε z y (B y)) ∧
      (∑ y, ((B y).card : ℝ)) ≤ 2*M*Fintype.card F := by
  obtain ⟨D,count,nz⟩ := J.exceptions z
  have one (y) : ∃ B, Consistent J P ε z y B ∧
      (B.card : ℝ) ≤ (M:ℝ) + if y ∈ D then (Fintype.card F : ℝ) else 0 := by
    by_cases hy : y ∈ D
    · exact ⟨univ,fun s hs => (hs (mem_univ s)).elim,by simp [hy]⟩
    rw [ite_eq_right hy,add_zero]
    by_cases scoreHigh : ε*Fintype.card F ≤ score (slopeWord h z y) (P z y)
    · obtain ⟨B,hB,e⟩ := select_index _ M (J.low z y _ (hp z y))
        (J.start z y _ (hp z y) (small.trans_le scoreHigh)) (nz y hy _)
      exact ⟨B,fun s hs _ => e s hs,Nat.cast_le.mpr hB⟩
    · exact ⟨∅,fun _ _ e => (scoreHigh e).elim,by simp⟩
  choose B ok cost using one
  refine ⟨B,ok,(sum_le_sum (s := univ) (fun y _ => cost y)).trans ?_⟩
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_univ,
    nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count)
    (show 0 ≤ (Fintype.card F : ℝ) by positivity)]

theorem Jets.fan (B : F → F → Finset F) (ok : ∀ z y, Consistent J P ε z y (B z y))
    (hp : ∀ z y, Low d (P z y)) : FanRoots d ε h P B := by
  intro o
  let Z := survives ε h P B o
  have one (z) (hz : z ∈ Z) : ∃ j, FirstNonzero (fun i => J.U i o (h o)) (j+1) ∧
      ∀ r, restrictJet J.U z (o.2-o.1*z) (P z (o.2-o.1*z)) j r = 0 := by
    obtain ⟨safe,rich,hitAt⟩ := (mem_filter.mp hz).2
    obtain ⟨j,first,e⟩ := ok z _ o.1 safe rich
    refine ⟨j,?_,e⟩
    simpa only [restrictJet,sub_add_cancel,Prod.mk.eta,← hitAt] using first
  by_cases ne : Z.Nonempty
  · obtain ⟨u,hu⟩ := ne
    obtain ⟨i,first,_⟩ := one u hu
    refine ⟨J.R o i,(J.U (i+1) o (h o))⁻¹,fun z hz => ?_⟩
    obtain ⟨j,first',eq⟩ := one z hz
    obtain rfl := Nat.succ.inj (first_unique first first')
    obtain ⟨g,hd,e,root,slope⟩ := J.along o i z _ (hp z _) eq
    refine ⟨g,hd,e,root,?_⟩
    rw [slope,← (mem_filter.mp hz).2.2.2,inv_mul_cancel₀ first.1]
  · exact ⟨0,0,fun z hz => (ne ⟨z,hz⟩).elim⟩

theorem bi_of_jets {t β : ℝ} (size : 2 ≤ ε*Fintype.card F) (rate : 6*t ≤ ε^2)
    (small : (M:ℝ) < ε*Fintype.card F) (budget : 4*(M:ℝ) ≤ β*ε*Fintype.card F)
    (build : ∀ h : F × F → F, Nonempty (Jets h d M)) : BiTest F d t ε β := by
  apply bi_of_roots size rate
  intro f p deg
  obtain ⟨J⟩ := build f
  choose B ok bound using J.drop_slope p deg small
  refine ⟨B,J.fan p B ok deg,(sum_le_sum (s := univ) fun z _ => bound z).trans ?_⟩
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right budget (sq_nonneg (Fintype.card F : ℝ))]

end General.Compressed.LineTest
