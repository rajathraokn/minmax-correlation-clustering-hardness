import PlaneMatch

/-! A table indexed by slope and intercept. A collapsed direction
has zero weight in the original test, so any constant reply works. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def rich (ε : ℝ) (u g : F → F) (s : F) :=
  if score u g < ε*Fintype.card F then 0 else hit (u s) (g s)

omit [Field F] in
theorem rich_nonneg (ε : ℝ) (u g : F → F) (s : F) : 0 ≤ rich ε u g s := by
  unfold rich
  split
  · exact le_rfl
  · exact hit_nonneg _ _

noncomputable def slopeWord (h : F × F → F) (z y : F) := fun s => h (s,y+s*z)

noncomputable def votes (ε : ℝ) (h : F × F → F) (P : F → F → F → F) (a : F × F) :=
  ∑ z, rich ε (slopeWord h z (a.2-a.1*z)) (P z (a.2-a.1*z)) a.1

variable (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n)
    (p : Set (Vec F n) → F → F)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (hp : ∀ L ∈ lines F n, Low d (p L)) (t ε : ℝ)
include hv hp in
theorem pull_reply (u : Seeds F n) :
    ∃ g, Low d g ∧ ∀ s, directionWeight v (kept f v p d t ε) (line u s) u.2 ≤
      rich ε (f ∘ line u) g s := by
  by_cases hu : u.2 = 0
  · exact ⟨fun _ => 0,⟨0,by simp,by simp⟩,fun s => by
      rw [directionWeight,ite_eq_left hu]; exact rich_nonneg _ _ _ _⟩
  let L := support u
  have hL : L ∈ lines F n := mem_image.mpr
    ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩,rfl⟩
  obtain ⟨e,he,_,eq⟩ := align hu (hv L hL).2.symm
  refine ⟨p L ∘ e,(hp L hL).change he,fun s => ?_⟩
  rw [directionWeight,ite_eq_right hu,rebase (show line u s ∈ support u from ⟨s,rfl⟩)]
  change anchorScore v _ (line u s) L ≤ _
  have same : score (f ∘ line u) (p L ∘ e) = score (f ∘ line (v L)) (p L) := by
    unfold score
    conv_rhs => rw [← Equiv.sum_comp e]
    simp only [Function.comp_apply,eq]
  rw [rich,same,Function.comp_apply,← eq,anchor_at v _ (mem_filter.mp (hv L hL).1).2]
  simp only [kept,trim,score,Function.comp_apply]
  split
  · split
    · exact le_rfl
    · exact hit_nonneg _ _
  next notTrim =>
    rw [ite_eq_right (not_or.mp notTrim).1]

omit [Fintype F] [DecidableEq F] in
theorem slope_image (w : Plane F n) (a : F × F) (z : F) :
    line (rowBase w (a.2-a.1*z),w.2.1+z • w.2.2) a.1 = onPlane w a := by
  simp only [line,onPlane,rowBase,sub_smul,smul_add,smul_smul]
  abel

include hv hp in
theorem pull_table (w : Plane F n) :
    ∃ P : F → F → F → F, (∀ z y, Low d (P z y)) ∧ ∀ (a : F × F) (z : F),
      directionWeight v (kept f v p d t ε) (onPlane w a) (w.2.1+z • w.2.2) ≤
        rich ε (slopeWord (f ∘ onPlane w) z (a.2-a.1*z)) (P z (a.2-a.1*z)) a.1 := by
  choose P hP bound using fun (z y : F) => pull_reply f v p hv hp t ε
    (rowBase w y,w.2.1+z • w.2.2)
  refine ⟨P,hP,fun a z => ?_⟩
  have h := bound z (a.2-a.1*z) a.1
  have wordEq : slopeWord (f ∘ onPlane w) z (a.2-a.1*z) =
      f ∘ line (rowBase w (a.2-a.1*z),w.2.1+z • w.2.2) := by
    funext s
    have e := slope_image w (s,a.2-a.1*z+s*z) z
    simp only [add_sub_cancel_right] at e
    exact congrArg f e.symm
  rw [wordEq]
  rwa [slope_image] at h

def BiTest (F : Type) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) (t ε β : ℝ) :=
  ∀ (h : F × F → F) (P : F → F → F → F), (∀ z y, Low d (P z y)) →
    ((univ.filter fun a : F × F =>
      ε * Fintype.card F ≤ votes ε h P a ∧
        ¬ explained d t h a).card : ℝ) ≤ β*(Fintype.card F : ℝ)^2

end General.Compressed.LineTest
