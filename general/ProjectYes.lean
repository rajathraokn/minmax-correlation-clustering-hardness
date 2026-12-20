import Projection
import DecoderFilter

/-! A perfect projection labeling only has to use short left labels on
sampled rows. A positive read count is essential for extracting a decode. -/
namespace General.Compressed.Decoder

variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

def ProjectYes (ok : ℕ → Point → Bool) (b : ℕ) : Prop :=
  ∀ i < T.tapes, ∀ y : ValidView m ok i, ∃ (q : ℕ → Cube n) (x : ℕ → ℕ → Cube n),
    ∀ j < T.slots, ∀ r < D.coins, Short b (x r j) ∧ ∀ s < D.reads,
      D.project (i,j) r s (x r j) (q (D.query (i,j) r s)) = some (T.answer i j y.val)

theorem encodesShort_of_project {ok : ℕ → Point → Bool} {b : ℕ}
    (reads : 0 < D.reads) (h : D.ProjectYes T ok b) : D.EncodesShort T ok b := by
  intro i hi y hy
  obtain ⟨q,x,hx⟩ := h i hi ⟨y,hy⟩
  refine ⟨q, fun j hj r hr => ?_⟩
  obtain ⟨hs,hp⟩ := hx j hj r hr
  have he (s) (h : s < D.reads) :
      D.answer (i,j) r s (x r j) = q (D.query (i,j) r s) ∧
        D.decode (i,j) r (x r j) = some (T.answer i j y) := by
    have e := hp s h
    unfold project at e
    split at e
    · exact ⟨by assumption, e⟩
    · cases e
  exact ⟨x r j,hs,(he 0 reads).2,fun s h => (he s h).1⟩

end General.Compressed.Decoder
