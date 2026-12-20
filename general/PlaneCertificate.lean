import PlaneSurvive

/-! A simple-root certificate can use a different equation at each
center, shared by all surviving slopes through that center. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def FanRoots (d : ℕ) (ε : ℝ) (h : F × F → F) (P : F → F → F → F)
    (B : F → F → Finset F) : Prop :=
  ∀ o : F × F, ∃ (R : Polynomial (MvPolynomial (Fin 2) F)) (a : F),
    ∀ z ∈ survives ε h P B o, ∃ g : Polynomial F,
      g.natDegree ≤ d ∧ (∀ s, g.eval (s-o.1) = P z (o.2-o.1*z) s) ∧
      (R.map (ray (coord (1,z)))).eval g = 0 ∧
      a * ((R.map (ray (coord (1,z)))).derivative.eval g).eval 0 = 1

theorem explain_fan {ε t : ℝ} {h : F × F → F} {P : F → F → F → F}
    {B : F → F → Finset F} (roots : FanRoots d ε h P B)
    (size : 2 ≤ ε*Fintype.card F) (rate : 6*t ≤ ε^2) (o : F × F)
    (many : ε*Fintype.card F/2 ≤ ((survives ε h P B o).card : ℝ)) :
    explained d t h o := by
  obtain ⟨R,a,ok⟩ := roots o
  let G := centered o (branch d R (h o) a)
  let Z := survives ε h P B o
  have matchLine (z) (hz : z ∈ Z) (s) : G (through o z s) = P z (o.2-o.1*z) s := by
    obtain ⟨g,hd,e,r,b⟩ := ok z hz
    have e0 := e o.1
    rw [sub_self,← (mem_filter.mp hz).2.2.2] at e0
    exact (fan_line o R (h o) a z g hd r e0 b s).trans (e s)
  have nonempty : Z.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp
    (lt_of_lt_of_le (by linarith only [size]) many))
  obtain ⟨z,hz⟩ := nonempty
  have center : h o = G o := by
    have eq := matchLine z hz o.1
    rw [show through o z o.1 = o by simp [through]] at eq
    exact (mem_filter.mp hz).2.2.2.trans eq.symm
  refine fan_explained o h G Z (centered_low o _ (cut_degree _)) center ?_ many size rate
  intro u hu
  simp_rw [matchLine u hu]
  exact (mem_filter.mp hu).2.2.1

theorem bi_of_roots {ε t β : ℝ} (size : 2 ≤ ε*Fintype.card F) (rate : 6*t ≤ ε^2)
    (cert : ∀ (h : F × F → F) (P : F → F → F → F), (∀ z y, Low d (P z y)) →
      ∃ B, FanRoots d ε h P B ∧
        ∑ z, ∑ y, ((B z y).card : ℝ) ≤ β*(Fintype.card F : ℝ)^2*(ε*Fintype.card F/2)) :
    BiTest F d t ε β := by
  intro h P hp
  obtain ⟨B,roots,count⟩ := cert h P hp
  apply le_of_mul_le_mul_right _ (show 0 < ε*Fintype.card F/2 by linarith)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun o ho => ?_)
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)).trans
      ((total_strikes B).trans_le count))
  obtain ⟨vote,fail⟩ := (mem_filter.mp ho).2
  have few := lt_of_not_ge (fun e => fail (explain_fan roots size rate o e))
  linarith only [vote,few,vote_count ε h P B o]

end General.Compressed.LineTest
