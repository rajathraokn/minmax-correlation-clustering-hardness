import PlaneShift
import PlaneResolve

namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def explained (d : ℕ) (t : ℝ) (f : F × F → F) (a : F × F) :=
  ∃ g ∈ explanations d t f, f a = g a

theorem select_explanation (d : ℕ) (t : ℝ) (f : F × F → F) (a : F × F) :
    ∃ g, BiLow d g ∧ (explained d t f a → g ∈ explanations d t f ∧ f a = g a) := by
  by_cases h : explained d t f a
  · obtain ⟨g,hg,e⟩ := h
    exact ⟨g,(mem_filter.mp (mem_filter.mp hg).1).2,fun _ => ⟨hg,e⟩⟩
  · exact ⟨fun _ => 0,fun _ _ => ⟨0,by simp,by simp⟩,fun e => (h e).elim⟩

omit [Fintype F] [DecidableEq F] in
theorem plane_line (w : Plane F n) (a b : F × F) (z : F) :
    onPlane w (a+z • b) = line (onPlane w a,b.2 • w.2.2 + b.1 • w.2.1) z := by
  simp only [onPlane,rowBase,line,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,add_smul,smul_add,smul_smul]
  abel

structure LineRoom (d q : ℕ) (t β : ℝ) : Prop where
  positive : 0 < t
  lower : 0 ≤ β
  upper : β ≤ 1
  degree : (d : ℝ) < t * q
  rate : 4*(d : ℝ) ≤ t^2 * q
  ambiguity : 2*(d : ℝ) ≤ β * q * t^2
  sample : 8 ≤ β * q * t^4

theorem explained_loss (w : Plane F n) (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    {t β : ℝ} (room : LineRoom d (Fintype.card F) t β)
    (g : F × F → F × F → F) (deg : ∀ a, BiLow d (g a))
    (spec : ∀ a, explained d t (f ∘ onPlane w) a →
      g a ∈ explanations d t (f ∘ onPlane w) ∧ f (onPlane w a) = g a a) :
    (∑ a, ∑ b, if explained d t (f ∘ onPlane w) a then
      miss (correct d t f v (onPlane w a) (onPlane w b)) (g a b) else 0)
      ≤ 2*β*(Fintype.card F : ℝ)^4 := by
  refine pair_loss _ (fun a b => by unfold miss; split_ifs <;> norm_num) _
    room.lower (few_fragile (f ∘ onPlane w) room.positive room.rate room.sample) ?_
  rintro ⟨a,b⟩ safe
  let u := (onPlane w a,b.2 • w.2.2 + b.1 • w.2.1)
  obtain ⟨B,hB,ok⟩ := resolve_line f v hv room.positive room.lower room.upper
    room.degree room.ambiguity u
  have count : (∑ z : F, if z ∈ B then (1:ℝ) else 0) ≤ β*Fintype.card F := by
    simpa only [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one] using hB
  refine le_trans (sum_le_sum fun z _ => ?_) count
  dsimp only
  split
  next e =>
    obtain ⟨hg,eq⟩ := spec _ e
    by_cases hz : z ∈ B
    · rw [ite_eq_left hz]
      unfold miss
      split <;> norm_num
    let P := fun r : F => g (a+z • b) (a+r • b)
    have good : t*Fintype.card F ≤ score (f ∘ line u) P := by
      by_contra! h
      apply safe
      refine mem_biUnion.mpr ⟨_,hg,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simpa only [score,Function.comp_apply,plane_line,P,u] using h
    rw [plane_line] at eq
    rw [plane_line,plane_line,ok z hz P (deg _ a b) good eq (z+1),ite_eq_right hz]
    simp [miss,P]
  · split <;> norm_num

end General.Compressed.LineTest
