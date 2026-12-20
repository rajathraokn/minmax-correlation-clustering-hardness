import LineMask

/-! For every generic slice the two sampled line parameters undergo a
permutation. The point table remains fixed across all local choices. -/
namespace General.Compressed.LineTest
open Finset
variable {X V Z S U F : Type} [Fintype X] [Fintype V] [Fintype Z]
    [Fintype S] [Fintype U] [DecidableEq F]

/-- Add independent coins for the constraint and requested input. -/
theorem Weak.extra {C : Finset (X → F)} {atPoint : V → Z → X}
    {legal : (Z → F) → Prop} {τ E : ℝ} (test : Weak C atPoint legal τ E) :
    Weak C (fun v : U × V => atPoint v.2) legal τ (Fintype.card U * E) := by
  intro f p hp hi
  by_contra h
  have bound (u : U) : ∑ v, ∑ z, hit (f (atPoint v z)) (p (u,v) z) ≤ E :=
    le_of_not_gt fun hu => h (test f (fun v => p (u,v)) (fun v => hp _) hu)
  rw [Fintype.sum_prod_type] at hi
  exact hi.not_ge (by simpa using sum_le_sum (s := univ) (fun u _ => bound u))

/-- The extension is an affine line on each ordinary slice. Multiplying
a fresh origin and direction by a nonzero coefficient and translating
the origin by a prescribed point is invertible. -/
def affineSeed {K A : Type} [Field K] [AddCommGroup A] [Module K A]
    (k : K) (hk : k ≠ 0) (b : A) : Equiv.Perm (A × A) where
  toFun p := (b + k • p.1,k • p.2)
  invFun p := (k⁻¹ • (p.1 - b),k⁻¹ • p.2)
  left_inv p := by simp [inv_smul_smul₀ hk]
  right_inv p := by simp [smul_inv_smul₀ hk]

def preserve (e : U → Equiv.Perm V) : Equiv.Perm (U × V) where
  toFun p := (p.1,e p.1 p.2)
  invFun p := (p.1,(e p.1).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

noncomputable def query (atPoint : V → Z → X) (shift : S → Equiv.Perm V)
    (v : V) (s : S) (z : Z) := atPoint (shift s v) z

theorem masked_total [Nonempty X] {C : Finset (X → F)} {atPoint : V → Z → X}
    {legal : (Z → F) → Prop} {τ E : ℝ} (test : Weak C atPoint legal τ E) (ht : 0 < τ)
    (f fallback : X → F) (far : ∀ g ∈ C, score fallback g ≤ τ * Fintype.card X)
    (shift : S → Equiv.Perm V) (p : V → S → Z → F) (hp : ∀ v s, legal (p v s)) :
    ∑ v, ∑ s, ∑ z, hit (mask (heavy C f τ) f fallback (query atPoint shift v s z))
      (p v s z) ≤ Fintype.card S * E := by
  rw [sum_comm]
  have h (s : S) : ∑ v, ∑ z, hit (mask (heavy C f τ) f fallback
      (query atPoint shift v s z)) (p v s z) ≤ E := by
    refine le_trans (le_of_eq ?_) (masked_bound test ht f fallback far
      (fun v => p ((shift s).symm v) s) (fun v => hp _ _))
    exact Fintype.sum_equiv (shift s) _ _ (fun v => by simp [query])
  simpa using sum_le_sum (s := univ) (fun s _ => h s)

end General.Compressed.LineTest
