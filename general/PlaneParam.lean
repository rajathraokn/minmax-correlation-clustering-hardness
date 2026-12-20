import ScalarRows

/-! Move the candidate test back to the parameters of an arbitrary
line. The exceptional set is independent of the proposed polynomial. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

open Polynomial

omit [Fintype F] [DecidableEq F] in
theorem Low.change {g u : F → F} (hg : Low d g) (hu : Low 1 u) :
    Low d (g ∘ u) := by
  obtain ⟨P,hP,eP⟩ := hg
  obtain ⟨Q,hQ,eQ⟩ := hu
  refine ⟨P.comp Q,?_,fun z => by rw [eval_comp,eQ,eP]; rfl⟩
  rw [natDegree_comp]
  simpa only [Nat.mul_one] using Nat.mul_le_mul hP hQ

omit [Fintype F] [DecidableEq F] in
theorem align {u v : Seeds F n} (hu : u.2 ≠ 0) (h : support u = support v) :
    ∃ e : Equiv.Perm F, Low 1 e ∧ Low 1 e.symm ∧ ∀ z, line v (e z) = line u z := by
  have a : u.1 ∈ support v := by rw [← h]; exact ⟨0,by simp [line]⟩
  have b : u.1 + u.2 ∈ support v := by rw [← h]; exact ⟨1,by simp [line]⟩
  obtain ⟨s,hs⟩ := a
  obtain ⟨r,hr⟩ := b
  have dir : u.2 = (r-s) • v.2 := by
    calc u.2 = (u.1+u.2) - u.1 := by simp
         _ = line v r - line v s := by rw [hr,hs]
         _ = _ := by simp [line,sub_smul]
  have ne : r-s ≠ 0 := by intro e; exact hu (by rw [dir,e,zero_smul])
  let e : Equiv.Perm F :=
    { toFun := fun z => s+z*(r-s)
      invFun := fun z => (z-s)*(r-s)⁻¹
      left_inv := fun z => by dsimp; rw [add_sub_cancel_left,mul_assoc,mul_inv_cancel₀ ne,mul_one]
      right_inv := fun z => by dsimp; rw [mul_assoc,inv_mul_cancel₀ ne,mul_one,add_sub_cancel] }
  refine ⟨e,affine _ _,?_,fun z => ?_⟩
  · have eq : (⇑e.symm) = fun z => -s*(r-s)⁻¹ + z*(r-s)⁻¹ := by
      funext z
      change (z-s)*(r-s)⁻¹ = _
      ring
    rw [eq]
    exact affine _ _
  · change v.1 + (s+z*(r-s)) • v.2 = u.1 + z • u.2
    rw [add_smul,← add_assoc,← smul_smul,← dir]
    exact congrArg (· + z • u.2) hs

theorem on_constant {t : ℝ} (rate : (d : ℝ) < t * Fintype.card F)
    (c : F) {p : F → F} (hp : Low d p) (h : t * Fintype.card F ≤ score (fun _ => c) p) :
    (fun _ => c) = p := by
  by_contra hn
  have b := low_roots (a := fun _ => c) (d := d) ⟨C c,by simp,fun _ => eval_C⟩ hp hn
  simp only [score,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  exact rate.not_ge (h.trans (Nat.cast_le.mpr b))

end General.Compressed.LineTest
