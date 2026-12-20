import Shared

/-! Reverse a projection decoder around its old right vertices.
For each fixed old left proof, the projected symbols at b must have
the same read distribution for every index served by b. -/
namespace General.Compressed.Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

structure Flip (U A : Type) where
  center : ℕ → D.Rows T → U
  proj : ℕ → (ℕ → Cube n) → U → Fin D.reads → A
  value : ℕ → (ℕ → Cube n) → D.Rows T → Fin D.reads → Option (Cube m)
  claim : ℕ → D.Rows T → Cube n → A
  agree : ∀ i < T.tapes, ∀ q : ℕ → Cube n, ∀ (e : D.Rows T) a (s : Fin D.reads) z,
    D.project (i,e.1.val) e.2.val s.val a (q (D.query (i,e.1.val) e.2.val s.val)) = some z →
    proj i q (center i e) s = claim i e a ∧ value i q e s = some z

namespace Flip
variable {D T} {U A : Type} [DecidableEq A] (F : D.Flip T U A)

noncomputable def cost {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n) (e : D.Rows T)
    (a : A) (S : Finset (ValidView m ok i)) : ℝ :=
  ∑ s, if F.proj i q (F.center i e) s = a then miss T e.1.val S (F.value i q e s) else 0

def Sound (ok : ℕ → Point → Bool) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ (q : ℕ → Cube n) (f : U → A),
    ∃ S : Finset (ValidView m ok i), S.card ≤ L ∧
      ∑ e, F.cost i q e (f (F.center i e)) S ≤ δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ)

theorem nonneg {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n) (e : D.Rows T)
    (a : A) (S : Finset (ValidView m ok i)) : 0 ≤ F.cost i q e a S :=
  sum_nonneg fun _ _ => by unfold miss; split_ifs <;> norm_num

theorem anti {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n) (e : D.Rows T)
    (a : A) : Antitone (F.cost (ok := ok) i q e a) := by
  intro S S' h
  refine sum_le_sum fun s _ => ?_
  split
  · unfold miss
    split
    · split <;> norm_num
    next hn =>
      split
      next hc =>
        exfalso
        apply hn
        rcases hc with h0 | ⟨y,hy,he⟩
        · exact Or.inl h0
        · exact Or.inr ⟨y,h hy,he⟩
      · exact le_rfl
  · exact le_rfl

theorem compare {ok : ℕ → Point → Bool} (i : ℕ) (hi : i < T.tapes) (q : ℕ → Cube n)
    (e : D.Rows T) (x : Cube n) (S : Finset (ValidView m ok i)) :
    D.rowCost T i q e x S ≤ F.cost i q e (F.claim i e x) S := by
  unfold rowCost
  rw [sum_range]
  refine sum_le_sum fun s _ => ?_
  cases he : D.project (i,e.1.val) e.2.val s.val x (q (D.query (i,e.1.val) e.2.val s.val)) with
  | none => simp [miss]; split_ifs <;> norm_num
  | some z =>
    obtain ⟨hv,hw⟩ := F.agree i hi q e x s z he
    rw [ite_eq_left hv, hw]

theorem upper {ok : ℕ → Point → Bool} (i : ℕ) (q : ℕ → Cube n)
    (e : D.Rows T) (a : A) (S : Finset (ValidView m ok i)) :
    F.cost i q e a S ≤ ((univ.filter fun s => F.proj i q (F.center i e) s = a).card : ℝ) := by
  unfold cost
  rw [← sum_filter]
  refine le_trans (sum_le_sum (g := fun _ => (1 : ℝ)) ?_) (by simp)
  intro s _
  unfold miss
  split <;> norm_num

end Flip
end General.Compressed.Decoder
