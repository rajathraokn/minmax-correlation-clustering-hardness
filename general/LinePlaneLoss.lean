import LinePlane

/-! A deterministic plane certificate implies that some anchor has
small average line distance. A certificate can use a different local
prediction per plane and anchor, without consistency across planes. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def cost (u p : F → F) := ∑ t, miss (u t) (p t)

theorem best_row (d : ℕ) (u : F → F) :
    ∃ p, Low d p ∧ ∀ b, Low d b → cost u p ≤ cost u b := by
  let C := univ.filter (Low d : (F → F) → Prop)
  have ne : C.Nonempty :=
    ⟨fun _ => 0,mem_filter.mpr ⟨mem_univ _,0,by simp,by simp⟩⟩
  obtain ⟨p,hp,e⟩ := C.exists_min_image (cost u) ne
  exact ⟨p,(mem_filter.mp hp).2,fun b hb => e b (mem_filter.mpr ⟨mem_univ _,hb⟩)⟩

noncomputable def localLoss (S : Finset (Vec F n)) (g : Vec F n → Vec F n → F)
    (Q : Plane F n → F × F → F → F → F) (w : Plane F n) (a : F × F) :=
  if onPlane w a ∈ S then
    ∑ u, ∑ t, miss (g (onPlane w a) (onPlane w (t,u))) (Q w a u t)
  else 0

def PlaneEvidence (d : ℕ) (S : Finset (Vec F n)) (g : Vec F n → Vec F n → F)
    (ρ : ℝ) :=
  ∃ Q : Plane F n → F × F → F → F → F, (∀ w a u, Low d (Q w a u)) ∧
    ∑ w, ∑ a, localLoss S g Q w a ≤
      ρ * (Fintype.card (Vec F n) : ℝ)^3 * (Fintype.card F : ℝ)^4

theorem plane_average (S : Finset (Vec F n)) (g : Vec F n → Vec F n → F)
    {ρ δ : ℝ} (cert : PlaneEvidence d S g ρ) (ne : S.Nonempty)
    (budget : ρ * Fintype.card (Vec F n) * Fintype.card F ≤
      S.card * δ * ((Fintype.card F : ℝ)-1)) :
    ∃ x ∈ S, CloseLines d (g x) δ := by
  obtain ⟨Q,hQ,hcost⟩ := cert
  let u := fun x y z (t : F) => g x (y+t • z)
  choose p hp best using fun x y z => best_row d (u x y z)
  let G := fun z : Plane F n => if z.1 ∈ S then
    cost (u z.1 z.2.1 z.2.2) (p z.1 z.2.1 z.2.2) else 0
  have pos (z) : 0 ≤ G z := by
    unfold G
    split
    · exact sum_nonneg fun _ _ => miss_pos _ _
    · exact le_rfl
  have b : (Fintype.card F : ℝ)^2 * ((Fintype.card F : ℝ)-1) * (∑ z, G z) ≤
      ∑ w, ∑ a, localLoss S g Q w a := by
    refine (plane_lift G pos).trans (sum_le_sum fun w _ => sum_le_sum fun a _ => ?_)
    by_cases h : onPlane w a ∈ S
    · simp only [localLoss,G,h,ite_true]
      exact sum_le_sum fun j _ => best _ _ _ _ (hQ w a j)
    · simp [localLoss,G,h]
  let N := (Fintype.card (Vec F n) : ℝ)
  let q := (Fintype.card F : ℝ)
  have hq : 1 < q := by
    unfold q
    exact_mod_cast Fintype.one_lt_card
  have le : (∑ z, G z) ≤ (S.card : ℝ) * (δ*N^2*q) := by
    apply le_of_mul_le_mul_left _ (show 0 < q^2*(q-1) by have := sub_pos.mpr hq; positivity)
    refine (b.trans hcost).trans ?_
    have h := mul_le_mul_of_nonneg_right budget
      (show 0 ≤ (Fintype.card (Vec F n) : ℝ)^2 * (Fintype.card F : ℝ)^3 by positivity)
    unfold N q
    linarith only [h]
  have e : (∑ z, G z) = ∑ x ∈ S, ∑ y, ∑ z, cost (u x y z) (p x y z) := by
    simp only [Plane,Fintype.sum_prod_type,G]
    simp
  rw [e] at le
  have le' : (∑ x ∈ S, ∑ y, ∑ z, cost (u x y z) (p x y z)) ≤ ∑ _x ∈ S, δ*N^2*q :=
    le.trans_eq (by rw [sum_const,nsmul_eq_mul])
  obtain ⟨x,hx,c⟩ := exists_le_of_sum_le ne le'
  exact ⟨x,hx,p x,hp x,c⟩

end General.Compressed.LineTest
