import CoordinateSum

/-! Regular composition of a robust outer test with a list decoder.
The routing bijection includes each occurrence of a repeated query. -/
namespace General.Compressed

structure Decoder (m n : ℕ) where
  locs : ℕ
  degree : ℕ
  coins : ℕ
  reads : ℕ
  route : ℕ → ℕ → ℕ × ℕ
  back : ℕ × ℕ → ℕ
  query : ℕ × ℕ → ℕ → ℕ → ℕ
  answer : ℕ × ℕ → ℕ → ℕ → Cube n → Cube n
  decode : ℕ × ℕ → ℕ → Cube n → Option (Cube m)
  guess : Point → Cube m
  block : Point → ℕ → Cube n

namespace Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

def ports := range D.locs ×ˢ range D.degree

structure Regular : Prop where
  locs : 0 < D.locs
  reads : 0 < D.reads
  coins : 0 < D.coins
  degree : 0 < D.degree
  route : ∀ i < D.locs, ∀ d < D.degree, D.route i d ∈ T.positions
  loc : ∀ i < D.locs, ∀ d < D.degree, T.atPos (D.route i d) = i
  back : ∀ i < D.locs, ∀ d < D.degree, D.back (D.route i d) = d
  onto : ∀ z ∈ T.positions, T.atPos z < D.locs ∧ D.back z < D.degree ∧
    D.route (T.atPos z) (D.back z) = z

def composed : ViewTest n where
  tapes := D.coins * D.locs
  slots := D.degree * D.reads
  query a b := let z := D.route (a % D.locs) (b / D.reads)
               Nat.pair z.1 (D.query z (a / D.locs) (b % D.reads))
  answer a b x := D.answer (D.route (a % D.locs) (b / D.reads)) (a / D.locs)
    (b % D.reads) (D.block (List.ofFn x) (b / D.reads))

def accept (a : ℕ) (x : Point) : Bool :=
  (List.range D.degree).all fun d =>
    decide (D.decode (D.route (a % D.locs) d) (a / D.locs) (D.block x d) = some (D.guess x))

def hits (p : ℕ → Cube n) (z : ℕ × ℕ) (r : ℕ) (x : Cube n) : ℝ :=
  ∑ j ∈ range D.reads,
    if D.answer z r j x = p (Nat.pair z.1 (D.query z r j)) then (1:ℝ) else 0

def piece (v : ℕ → Cube n) (r : ℕ) (z : ℕ × ℕ) :=
  D.block (List.ofFn (v (r * D.locs + T.atPos z))) (D.back z)

def claimed (v : ℕ → Cube n) (r i : ℕ) := D.guess (List.ofFn (v (r * D.locs + i)))

/-- Each outer local view has an inner proof decoding every requested symbol. -/
def Encodes (ok : ℕ → Point → Bool) : Prop :=
  ∀ i < T.tapes, ∀ y : Cube m, ok i (List.ofFn y) = true →
    ∃ p : ℕ → Cube n, ∀ j < T.slots, ∀ r < D.coins, ∃ x : Cube n,
      D.decode (i,j) r x = some (T.answer i j y) ∧
      ∀ s < D.reads, D.answer (i,j) r s x = p (D.query (i,j) r s)

/-- Only simultaneous successful decodings need a short representation. -/
def Packs : Prop :=
  ∀ i < D.locs, ∀ r < D.coins, ∀ a : Cube m, ∀ f : ℕ → Cube n,
    (∀ d < D.degree, D.decode (D.route i d) r (f d) = some a) →
    ∃ x : Cube n, D.guess (List.ofFn x) = a ∧ ∀ d < D.degree, D.block (List.ofFn x) d = f d

def Covered {L : ℕ} (V : Fin L → ℕ → Cube m) (z : ℕ × ℕ) (a : Option (Cube m)) : Prop :=
  a = none ∨ ∃ l, a = some (T.proposed (V l) z)

/-- Rejected blocks do not contribute. Bound the decoding error against a common list of at most L local views per tape.
Use only when every tape has an accepting view, so lists can be padded. -/
def ListSound (ok : ℕ → Point → Bool) (L : ℕ) (δ : ℝ) : Prop := by
  classical
  exact ∀ p : ℕ → Cube n, ∃ V : Fin L → ℕ → Cube m, (∀ l, T.Accepting ok (V l)) ∧
    ∀ x : ℕ → ℕ × ℕ → Cube n,
      (∑ r ∈ range D.coins, ∑ z ∈ T.positions,
        if Covered T V z (D.decode z r (x r z)) then 0 else D.hits p z r (x r z)) ≤
        δ * ((D.coins * (T.tapes*T.slots) * D.reads : ℕ) : ℝ)

end Decoder
end General.Compressed
