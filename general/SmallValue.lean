import Tensor
import Collision

/-! Small-value parallel repetition for arbitrary finite projection games
with uniform edge occurrences. No regularity or simplicity is needed. -/
namespace General.Compressed

open Cslib.Complexity Cslib.PCP Cslib.PCP.Encoded LabelCoverRepetition

variable {A B : Type} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
  [DecidableEq B]

theorem collision_pow (G : Graph (A → B)) {δ : ℝ} (hd : 0 < δ)
    (low : 1 - (G.toGraph projectionEval).unsatVal ≤ δ) (k : ℕ)
    (f g : ℕ → Fin k → A) :
    collision (LabelCoverRepetition.pow k G).edges.get f g ≤ (2 * Real.sqrt δ)^k := by
  classical
  induction k with
  | zero =>
    rw [pow_zero]
    exact (collision_le_value _ f g).trans (sub_le_self _ (ConstraintGraph.unsatVal_nonneg _))
  | succ k ih =>
    rw [collision_succ,pow_succ']
    exact collision_step _ _ hd (by positivity)
      (fun a c => (collision_le_value G a c).trans low) ih f g

theorem small_value_pow (G : Graph (A → B)) {δ : ℝ} (hd : 0 < δ)
    (low : 1 - (G.toGraph projectionEval).unsatVal ≤ δ) (t : ℕ) :
    1 - ((LabelCoverRepetition.pow (4*t) G).toGraph projectionEval).unsatVal ≤
      (4*δ)^t := by
  by_cases ne : G.edges = []
  · let _ : IsEmpty (Fin G.edges.length) := ⟨by simp [ne]⟩
    rw [ConstraintGraph.unsatVal_of_isEmpty,sub_zero] at low
    refine le_trans (sub_le_self _ (ConstraintGraph.unsatVal_nonneg _)) ?_
    exact one_le_pow₀ (by linarith)
  have hn : (LabelCoverRepetition.pow (4*t) G).edges ≠ [] := by
    rw [← List.length_pos_iff,length_edges_pow]
    exact Nat.pow_pos (List.length_pos_iff.mpr ne)
  obtain ⟨f,up⟩ := value_sq_le_collision _ hn
  have h := up.trans (collision_pow G hd low _ f f)
  have eq : (2 * Real.sqrt δ)^(4*t) = ((4*δ)^t)^2 := by
    rw [show 4*t = 2*(t*2) by ring,pow_mul,mul_pow,Real.sq_sqrt hd.le,pow_mul]
    norm_num
  rw [eq] at h
  exact le_of_sq_le_sq h (by positivity)

/-- The arithmetic cutoff already ensures the single-copy denominator is positive. -/
theorem BaseGames.smallValue {a c d : ℕ} (S : BaseGames a c d) : S.SmallValue := by
  intro φ
  let _ := S.dec φ
  let _ : Nonempty (S.left φ) := ⟨(S.L φ).get (fun _ => false)⟩
  let _ : Nonempty (S.right φ) := ⟨(S.R φ).get (fun _ => false)⟩
  let _ : Fintype (S.left φ) := Fintype.ofInjective _ (S.L φ).roundtrip.injective
  let _ : Fintype (S.right φ) := Fintype.ofInjective _ (S.R φ).roundtrip.injective
  have pos : 0 < (sourceG c (scale (S.N φ)) : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (source_scale_large (S.large φ)).1)
  dsimp only
  intro low
  have h := small_value_pow (S.game φ) (by positivity) low (4*(c+1)+1)
  rw [sourceRounds,Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  simpa only [← mul_div_assoc,mul_one] using h

end General.Compressed
