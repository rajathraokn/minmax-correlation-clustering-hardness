import EdgeAverage
import Shared

/-! Replace each nonempty read neighborhood by the same number of reads
using a modular sampler. The original distribution picks a symbol uniformly,
then a row coin uniformly, then a neighbor uniformly within that row. -/
namespace General.Compressed.Decoder
open Finset

theorem sample_rows {E : Type} [Fintype E] {d : E → ℕ} (pos : ∀ e, 0 < d e)
    (k : ℕ) {δ τ : ℝ} (fit : ∀ e, (d e : ℝ) ≤ τ * k)
    (b : ∀ e, Fin (d e) → ℝ) (nn : ∀ e y, 0 ≤ b e y) (le : ∀ e y, b e y ≤ 1)
    (h : ∑ e, ((∑ y, b e y) / (d e : ℝ)) ≤ δ * Fintype.card E) :
    ∑ e, ∑ s, b e (modSampler (d e) k (pos e) s) ≤
      (δ + τ) * ((Fintype.card E * k : ℕ) : ℝ) := by
  have cmp (e : E) := (modSampler_bound (d e) k (pos e) (b e) (nn e) (le e)).trans
    (add_le_add_right (fit e) _)
  have bound := sum_le_sum (s := univ) (fun e _ => cmp e)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_univ] at bound
  refine bound.trans ((add_le_add_left (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)) _).trans ?_)
  push_cast
  exact le_of_eq (by ring)

variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

/-- The read enumerator must implement the stated edge distribution.
The error charge is paid before any loss for splitting left labels. -/
theorem shared_of_sampling {U : Type} {u : ℕ → D.Rows T → U}
    {ok : ℕ → Point → Bool} {L : ℕ} {δ τ : ℝ}
    (d : ℕ → D.Rows T → ℕ) (pos : ∀ i e, 0 < d i e)
    (fit : ∀ i < T.tapes, ∀ e, (d i e : ℝ) ≤ τ * D.reads)
    (graph : ∀ i < T.tapes, ∀ (q : ℕ → Cube n) (f : U → Cube n),
      ∃ (S : Finset (ValidView m ok i)) (b : ∀ e, Fin (d i e) → ℝ),
        S.card ≤ L ∧ (∀ e y, 0 ≤ b e y) ∧ (∀ e y, b e y ≤ 1) ∧
        (∑ e, ((∑ y, b e y) / (d i e : ℝ)) ≤ δ * Fintype.card (D.Rows T)) ∧
        ∀ e, D.rowCost T i q e (f (u i e)) S =
          ∑ s, b e (modSampler (d i e) D.reads (pos i e) s)) :
    D.SharedSound T u ok L (δ + τ) := by
  intro i hi q f
  obtain ⟨S,b,hs,nn,le,h,hb⟩ := graph i hi q f
  refine ⟨S,hs,?_⟩
  simp_rw [hb]
  have sz : Fintype.card (D.Rows T) = D.coins * T.slots := by simp [Rows, Nat.mul_comm]
  simpa only [sz] using sample_rows (pos i) D.reads (fit i hi) b nn le h

end General.Compressed.Decoder
