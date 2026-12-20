import Pairing

/-! A coordinate per observed right vertex and answer. Parallel edge
occurrences stay distinct in the summation. -/
namespace General.Compressed

open Finset

variable {F A C D : Type} [Fintype F] [Fintype D] [DecidableEq D]

def destinations (h : F → Arc C D) := univ.image fun i => (h i).dst

abbrev Seeds (h : F → Arc C D) := ↥(destinations h) × D

def channel (h : F → Arc C D) (i : F) (x : C) : Seeds h :=
  (⟨(h i).dst,mem_image_of_mem _ (mem_univ i)⟩,(h i).constraint x)

noncomputable def amplitude (h : F → Arc C D) (i : F) (x : C) (o : Seeds h) :=
  if o = channel h i x then Real.sqrt (coeff h (h i).dst) else 0

theorem amplitude_dot (h : F → Arc C D) (i j : F) (x y : C) :
    ∑ o, amplitude h i x o * amplitude h j y o =
      weight h (i,j) * (if (h i).constraint x = (h j).constraint y then (1:ℝ) else 0) := by
  simp only [amplitude,ite_mul,zero_mul,sum_ite_eq',mem_univ,ite_true]
  by_cases eq : (h i).dst = (h j).dst
  · simp [channel,weight,Prod.mk.injEq,eq,mul_ite,
      Real.mul_self_sqrt (coeff_nonneg h _)]
  · simp [channel,weight,Prod.mk.injEq,Subtype.ext_iff,eq]

variable [Fintype A] [DecidableEq A]

noncomputable def signal (h : F → Arc C D) (f : ℕ → A) (g : ℕ → C)
    (o : Seeds h) (a : A) :=
  ∑ i, if a = f (h i).src then amplitude h i (g (h i).src) o else 0

omit [Fintype D] [Fintype A] in
theorem signal_nonneg (h : F → Arc C D) (f : ℕ → A) (g : ℕ → C)
    (o : Seeds h) (a : A) : 0 ≤ signal h f g o a := by
  apply sum_nonneg
  intro i _
  unfold amplitude
  split_ifs <;> positivity

theorem signal_sq (h : F → Arc C D) (f : ℕ → A) (g : ℕ → C) :
    ∑ o, (∑ a, signal h f g o a)^2 = collision h g g := by
  have mass (o : Seeds h) : ∑ a, signal h f g o a =
      ∑ i, amplitude h i (g (h i).src) o := by
    unfold signal
    rw [sum_comm]
    simp
  simp only [mass,pow_two,sum_mul_sum]
  rw [sum_comm]
  unfold collision
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => amplitude_dot _ _ _ _ _

omit [Fintype D] in
private theorem signal_eval (h : F → Arc C D) (f : ℕ → A) (g : ℕ → C)
    (o : Seeds h) (v : A → ℝ) :
    ∑ a, signal h f g o a * v a =
    ∑ i, amplitude h i (g (h i).src) o * v (f (h i).src) := by
  simp only [signal,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

omit [Fintype D] in
private theorem local_dot (h : F → Arc C D) (f f' : ℕ → A) (g g' : ℕ → C)
    (R : A → A → Prop) [DecidableRel R] (o : Seeds h) :
    (∑ a, ∑ c, if R a c then signal h f g o a * signal h f' g' o c else 0) =
    ∑ i, ∑ j, if R (f (h i).src) (f' (h j).src) then
      amplitude h i (g (h i).src) o * amplitude h j (g' (h j).src) o else 0 := by
  let v (a : A) := ∑ c, signal h f' g' o c * (if R a c then (1:ℝ) else 0)
  rw [show (∑ a, ∑ c, if R a c then signal h f g o a * signal h f' g' o c else 0) =
      ∑ a, signal h f g o a * v a by simp [v,mul_sum,mul_ite],signal_eval]
  apply sum_congr rfl
  intro i _
  unfold v
  rw [signal_eval]
  simp [mul_sum,mul_ite]

theorem signal_dot (h : F → Arc C D) (f f' : ℕ → A) (g g' : ℕ → C)
    (R : A → A → Prop) [DecidableRel R] :
    (∑ o, ∑ a, ∑ c, if R a c then signal h f g o a * signal h f' g' o c else 0) =
    ∑ p : F × F, if R (f (h p.1).src) (f' (h p.2).src) then
      weight h p * (if (h p.1).constraint (g (h p.1).src) =
        (h p.2).constraint (g' (h p.2).src) then (1:ℝ) else 0) else 0 := by
  simp_rw [local_dot]
  rw [sum_comm,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases win : R (f (h i).src) (f' (h j).src) <;> simp [win,amplitude_dot]

end General.Compressed
