import Star
import FlipBound

/-! The hypothesis quantifies over original proofs, with a single label
per old vertex. Center and read occurrences have uniform weights. -/

namespace General.Compressed.Decoder.Star
open Finset
variable {m n : ℕ} {D : Decoder m n} {T : ViewTest m}
    {U A X : Type} [DecidableEq A] [Fintype A] [Nonempty A] (G : D.Star T U A X)

theorem sound {ok : ℕ → Point → Bool} {L t : ℕ} (ht : 0 < t)
    (old : ∀ i < T.tapes, ∀ (l : ℕ → X) (f : U → A),
      ∃ S : Finset (ValidView m ok i), S.card ≤ L ∧
        (∑ e : D.Rows T, ∑ s : Fin D.reads,
          let v := G.center i e
          let a := l (G.nbr i v s)
          if G.proj i v s a = f v then miss T e.1.val S (G.value i e s a) else 0) ≤
          1 / (4 * (t : ℝ)^2) * ((D.coins * T.slots * D.reads : ℕ) : ℝ)) :
    D.ProjectSound T ok (2*t*L) (1/t) :=
  G.flip.at_rate (fun i hi q f => old i hi (fun k => G.parse (q k)) f) ht

theorem length_fit {d L t : ℕ} (ht : 2 ≤ t) (hL : L ≤ t ^ d) :
    2*t*L ≤ t ^ (d+2) := by
  calc 2*t*L ≤ t*t*t^d := Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) hL
       _ = _ := by ring

end General.Compressed.Decoder.Star
