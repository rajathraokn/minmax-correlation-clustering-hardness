import StarProof

namespace General.Compressed.StarGame
open Cslib.Complexity Cslib.Logic.PL Finset

/-- General form: for any partial extension `f : A → Option B`, the payoff
collected on a matching projection is dominated by the payoff at the
defaulted label. -/
theorem partial_proj_bound_ext {A B : Type*} [DecidableEq A]
    (p x : Option A) (f : A → Option B) (bad : Option B → ℝ)
    (hbad : ∀ y, 0 ≤ bad y) (hnone : bad none = 0) (d : A) :
    (if p = x then bad (p.bind f) else 0) ≤
      if p = some (x.getD d) then bad (f (x.getD d)) else 0 := by
  rcases p with _ | a
  · cases x <;> simp [hnone]
  · by_cases h : some a = x
    · subst x; simp
    · rw [ite_eq_right h]
      split
      · exact hbad _
      · exact le_rfl

/-- Pointwise bound on a partial projection with a decoded word `b`. -/
theorem partial_proj_bound {A B : Type*} [DecidableEq A]
    (p x : Option A) (b : Option B) (bad : Option B → ℝ)
    (hbad : ∀ y, 0 ≤ bad y) (hnone : bad none = 0) (d : A) :
    (if p = x then bad (p.bind fun _ => b) else 0) ≤
      if p = some (x.getD d) then bad b else 0 :=
  partial_proj_bound_ext p x (fun _ => b) bad hbad hnone d


variable {m : CNF ℕ → ℕ} {T : ∀ φ, ViewTest (m φ)} {loss : CNF ℕ → ℝ}
    (W : Wiring T loss) (G : ∀ φ, StarGame (m φ)) (A C : ℕ) (symbol : CNF ℕ → ℕ)
    (φ : CNF ℕ) (fit : (G φ).reads * (G φ).bits ≤ bitBudget A C φ)
    {ok : ℕ → Point → Bool}

include fit in
theorem project_no {L t : ℕ} (ht : 0 < t)
    (h : (G φ).Sound (W.test φ) ok L (1 / (4 * (t : ℝ)^2))) :
    (installed W G A C symbol φ).ProjectSound (W.test φ) ok (2*t*L) (1/t) := by
  apply (star W G A C symbol φ fit).sound ht
  intro i hi l f
  let d : Cube (G φ).height := fun _ => false
  obtain ⟨S,hS,hb⟩ := h i hi l (fun v => (f v).getD d)
  refine ⟨S,hS,le_trans ?_ hb⟩
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun j _ => sum_le_sum fun r _ => sum_le_sum fun s _ => ?_
  let g := G φ
  let p := (i,j.val)
  let a := l (g.query p r.val s.val)
  exact partial_proj_bound (g.projection p r.val s.val a) (f (g.center p r.val))
    (g.value p r.val s.val a) (Decoder.miss (W.test φ) j.val S)
    (fun _ => by unfold Decoder.miss; split <;> norm_num) (by simp [Decoder.miss]) d

end General.Compressed.StarGame
