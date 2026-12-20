import PlaneIndex

/-! Abstract the evaluations of successive ordinary derivatives. The
top derivative has a nonzero vertical slice, so at most M intercepts
per slope can have all derivatives vanish identically. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def restrictJet (U : ℕ → F × F → F → F) (z y : F) (p : F → F) (i : ℕ) (s : F) :=
  U i (s,y+s*z) (p s)

structure Jets (h : F × F → F) (d M : ℕ) where
  U : ℕ → F × F → F → F
  graph : ∀ o, U 0 o (h o) = 0
  low : ∀ z y p, Low d p → ∀ i, Low M (restrictJet U z y p i)
  top : ∃ (k : ℕ) (s : F) (A : F → F), Low M A ∧ A ≠ (fun _ => 0) ∧
    ∀ t b, U k (s,t) b = A t
  R : F × F → ℕ → Polynomial (MvPolynomial (Fin 2) F)
  along : ∀ o i z p, Low d p → (∀ s, restrictJet U z (o.2-o.1*z) p i s = 0) →
    ∃ g : Polynomial F, g.natDegree ≤ d ∧ (∀ s, g.eval (s-o.1) = p s) ∧
      ((R o i).map (ray (coord (1,z)))).eval g = 0 ∧
      (((R o i).map (ray (coord (1,z)))).derivative.eval g).eval 0 = U (i+1) o (p o.1)

variable {h : F × F → F} {M : ℕ}

theorem Jets.exceptions (J : Jets h d M) (z : F) :
    ∃ D : Finset F, D.card ≤ M ∧ ∀ y ∉ D, ∀ p : F → F, ∃ i s, restrictJet J.U z y p i s ≠ 0 := by
  obtain ⟨k,s,A,hA,ne,eq⟩ := J.top
  let D := univ.filter fun t => A t = 0
  have count : D.card ≤ M := low_roots hA ⟨0,by simp,by simp⟩ ne
  refine ⟨D.image (fun t => t-s*z),card_image_le.trans count,fun y hy p => ⟨k,s,?_⟩⟩
  rw [restrictJet,eq]
  exact fun e => hy (mem_image.mpr ⟨y+s*z,mem_filter.mpr ⟨mem_univ _,e⟩,add_sub_cancel_right _ _⟩)

theorem Jets.start (J : Jets h d M) (z y : F) (p : F → F) (hp : Low d p)
    (many : (M:ℝ) < score (slopeWord h z y) p) : ∀ x, restrictJet J.U z y p 0 x = 0 := by
  by_contra! e
  obtain ⟨s,ne⟩ := e
  have bound := low_roots (b := fun _ => 0) (J.low z y p hp 0) ⟨0,by simp,by simp⟩
    (fun e => ne (congrFun e s))
  simp only [score,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at many
  apply many.not_ge
  refine Nat.cast_le.mpr ((card_le_card ?_).trans bound)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change J.U 0 (x,y+x*z) (p x) = 0
  rw [← (mem_filter.mp hx).2]
  exact J.graph _

end General.Compressed.LineTest
