import LineJohnson
import LineAnchors

/-! A correction anchored at x. Resolve the line using a single fixed
parametrization for each support. When no unique answer exists use zero.
The on-line guarantee is only for a unique matching candidate. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def candidates (d : ℕ) (t : ℝ) (u : F → F) : Finset (F → F) :=
  univ.filter fun p => Low d p ∧ t * Fintype.card F ≤ score u p

noncomputable def conflicts (C : Finset (F → F)) :=
  univ.filter fun z => ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a z = b z

theorem few_conflicts (u : F → F) {t ε : ℝ} (ht : 0 < t) (he : ε ≤ 1)
    (rate : 2*(d : ℝ) ≤ ε * Fintype.card F * t^2) :
    ((conflicts (candidates d t u)).card : ℝ) ≤ ε * Fintype.card F := by
  have r : (d : ℝ) ≤ t^2 * Fintype.card F / 2 := by
    linarith only [rate,mul_le_mul_of_nonneg_right he
      (show 0 ≤ (Fintype.card F : ℝ) * t^2 by positivity)]
  have b := weak_johnson (candidates d t u) u ht r (fun _ h => (mem_filter.mp h).2.1)
    (fun _ h => (mem_filter.mp h).2.2)
  exact le_of_mul_le_mul_right (b.2.trans rate) (by positivity : 0 < t^2)

omit [Fintype F] [DecidableEq F] in
theorem join_support (v : Seeds F n) {x y : Vec F n} (hx : x ∈ support v)
    (hy : y ∈ support v) (ne : y ≠ x) :
    support (x,y-x) = support v := by
  rw [← rebase hx] at hy ⊢
  obtain ⟨z,rfl⟩ := hy
  have hz : z ≠ 0 := by intro h; exact ne (by simp [line,h])
  simp only [line,add_sub_cancel_left]
  ext w
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a*z,by simp [line,smul_smul]⟩
  · rintro ⟨a,rfl⟩
    exact ⟨a*z⁻¹,by simp [line,smul_smul,hz]⟩

noncomputable def param (v : Seeds F n) (x : Vec F n) :=
  if h : x ∈ support v then Classical.choose h else 0

omit [Fintype F] [DecidableEq F] in
theorem param_line {v : Seeds F n} (hv : v.2 ≠ 0) (z : F) : param v (line v z) = z := by
  have h : line v z ∈ support v := ⟨z,rfl⟩
  rw [param,dite_eq_left h]
  exact cancel_coeff hv (add_left_cancel (Classical.choose_spec h))

noncomputable def resolve (P : (F → F) → Prop) (i : F) :=
  if h : ∃! a, P a then h.exists.choose i else 0

noncomputable def correct (d : ℕ) (t : ℝ) (f : Vec F n → F)
    (v : Set (Vec F n) → Seeds F n) (x y : Vec F n) :=
  if y = x then f x else
    let w := v (support (x,y-x))
    let P := fun a => a ∈ candidates d t (f ∘ line w) ∧ a (param w x) = f x
    resolve P (param w y)

theorem correct_at (t : ℝ) (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n)
    {L : Set (Vec F n)} (hv : (v L).2 ≠ 0) (hl : support (v L) = L)
    (z : F) {a : F → F} (ha : a ∈ candidates d t (f ∘ line (v L)))
    (hitAt : f (line (v L) z) = a z)
    (unique : z ∉ conflicts (candidates d t (f ∘ line (v L)))) (r : F) :
    correct d t f v (line (v L) z) (line (v L) r) = a r := by
  rw [correct]
  split
  next e =>
    have er : r = z := cancel_coeff hv (add_left_cancel e)
    exact hitAt.trans (congrArg a er.symm)
  next ne =>
    rw [(join_support (v L) ⟨z,rfl⟩ ⟨r,rfl⟩ ne).trans hl]
    simp only [param_line hv]
    have h : ∃! b, b ∈ candidates d t (f ∘ line (v L)) ∧ b z = f (line (v L) z) := by
      refine ⟨a,⟨ha,hitAt.symm⟩,fun b hb => ?_⟩
      by_contra hn
      exact unique (mem_filter.mpr ⟨mem_univ _,b,hb.1,a,ha,hn,hb.2.trans hitAt⟩)
    rw [resolve,dite_eq_left h,h.unique h.exists.choose_spec ⟨ha,hitAt.symm⟩]

end General.Compressed.LineTest
