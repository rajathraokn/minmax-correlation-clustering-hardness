import Reindex
import Signal
import SeedBound

namespace General.Compressed

open Cslib.PCP.Encoded LabelCoverRepetition Finset

variable {E F A B : Type} [Fintype E] [Fintype F] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] {k : ℕ}

private def lead (f : ℕ → Fin (k+1) → A) (u v : ℕ) := f (Nat.pair u v) 0

private def rest (f : ℕ → Fin (k+1) → A) (u v : ℕ) := Fin.tail (f (Nat.pair u v))

private noncomputable def sectionVec (h : F → Arc (Fin k → A) (Fin k → B))
    (f : ℕ → Fin (k+1) → A) (u : ℕ) := signal h (lead f u) (rest f u)

omit [Fintype E] [Fintype F] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] in
private theorem cons_iff (a b : B) (x y : Fin k → B) :
    (Fin.cons a x : Fin (k+1) → B) = Fin.cons b y ↔ a = b ∧ x = y := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h 0,funext fun i => by simpa using congrFun h i.succ⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem collision_step (e : E → Arc A B) (h : F → Arc (Fin k → A) (Fin k → B))
    [Nonempty A] {δ M : ℝ} (hd : 0 < δ) (hM : 0 ≤ M)
    (base : ∀ a c, collision e a c ≤ δ) (tail : ∀ f g, collision h f g ≤ M)
    (f g : ℕ → Fin (k+1) → A) :
    collision (fun p : E × F => consEdge (e p.1) (h p.2)) f g ≤ (2 * Real.sqrt δ) * M := by
  have mass (z : ℕ → Fin (k+1) → A) (u : ℕ) :
      ∑ o, (∑ a, sectionVec h z u o a)^2 ≤ M := by
    rw [sectionVec,signal_sq]
    exact tail _ _
  have bound := seed_bound (fun p : E × E => (e p.1).src) (fun p => (e p.2).src)
    (weight e) (weight_nonneg e) (weight_sum_le e)
    (fun p a c => (e p.1).constraint a = (e p.2).constraint c)
    δ M hd hM base (sectionVec h f) (sectionVec h g)
    (fun _ => signal_nonneg _ _ _) (fun _ => signal_nonneg _ _ _) (mass f) (mass g)
  refine le_trans (le_of_eq ?_) bound
  simp only [sectionVec,signal_dot]
  simp only [collision,Fintype.sum_prod_type,Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [weight_cons]
  simp only [consEdge,cons_iff,ite_and,mul_ite,mul_zero,mul_one]
  rfl

end General.Compressed
