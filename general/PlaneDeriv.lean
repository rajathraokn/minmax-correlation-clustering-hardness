import PlaneSubst

namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {m d : ℕ}

noncomputable def jetsOf (P : Equation F) (i : ℕ) := atPoint (derivative^[i] P)

theorem jets_low (P : Equation F) (b : Bounded P m) (z y : F) (p : F → F)
    (hp : Low d p) (i : ℕ) :
    Low ((d+2)*m) (restrictJet (jetsOf P) z y p i) := by
  obtain ⟨g,hd,e⟩ := hp
  refine ⟨_,restrict_degree _ (b.iter i) (0,y) z g hd,fun s => ?_⟩
  simp only [restrict_eval,through,zero_mul,sub_zero,zero_add,e,restrictJet,jetsOf]

variable [Fintype F] [DecidableEq F]

theorem jets_along (P : Equation F) (b : Bounded P m)
    (small : (d+2)*m < Fintype.card F) (o : F × F) (i : ℕ) (z : F) (p : F → F)
    (hp : Low d p) (vanish : ∀ s, restrictJet (jetsOf P) z (o.2-o.1*z) p i s = 0) :
    ∃ g : F[X], g.natDegree ≤ d ∧ (∀ s, g.eval (s-o.1) = p s) ∧
      (restrictEq (derivative^[i] P) o z g) = 0 ∧
      (((derivative^[i] P).map (affineRay o z)).derivative.eval g).eval 0 =
        jetsOf P (i+1) o (p o.1) := by
  obtain ⟨G,hG,e⟩ := hp
  let g := G.comp (X+C o.1)
  have hd : g.natDegree ≤ d := by
    unfold g
    rw [natDegree_comp,natDegree_X_add_C,mul_one]
    exact hG
  have eg (t : F) : g.eval t = p (o.1+t) := by
    unfold g
    rw [eval_comp,eval_add,eval_X,eval_C,e,add_comm]
  refine ⟨g,hd,fun s => by rw [eg,add_sub_cancel],?_,?_⟩
  · let Q := restrictEq (derivative^[i] P) o z g
    have low := restrict_degree _ (b.iter i) o z g hd
    by_contra ne
    have a := root_count id Function.injective_id Q ne (fun _ => True) (fun t _ => by
      unfold Q
      rw [id,restrict_eval,eg]
      exact vanish (o.1+t))
    simp only [filter_true,card_univ] at a
    exact small.not_ge (a.trans low)
  · rw [derivative_map,← Function.iterate_succ_apply' derivative i P]
    change (restrictEq (derivative^[i+1] P) o z g).eval 0 = _
    rw [restrict_eval,eg,add_zero,show through o z o.1 = o by simp [through]]
    rfl

end General.Compressed.LineTest
