import MixLabels
import Aggregate
import DecoderRoute
import LocalVerifier

/-! Regularization by rotating the incidences at each proof location. -/
namespace General.Compressed

abbrev Pos := ℕ × ℕ
abbrev Turn := Pos → ℕ → Pos × ℕ

namespace ViewTest
variable {m : ℕ} (T : ViewTest m)

def fiber (y : ℕ) := T.positions.filter fun z => T.atPos z = y

def Realizes (k : ℕ) (turn : Turn) (ε : ℝ) : Prop :=
  ∀ y, ∃ G : Cslib.RotationMap ↥(T.fiber y) (Fin k), G.spectralExpansion ≤ ε ∧
    ∀ z : ↥(T.fiber y), ∀ d : Fin k, turn z.val d.val =
      ((G.rot (z,d)).1.val,(G.rot (z,d)).2.val)

def rank (z : Pos) := z.1 * T.slots + z.2
def unrank (u : ℕ) : Pos := (u / T.slots,u % T.slots)

def spread (k : ℕ) (turn : Turn) : ViewTest m where
  tapes := T.tapes
  slots := T.slots * k
  query i u := T.rank (turn (i,u/k) (u%k)).1
  answer i u x := T.answer i (u/k) x

def incoming (k : ℕ) (turn : Turn) (u d : ℕ) : Pos :=
  let v := turn (T.unrank u) d
  (v.1.1,v.1.2*k + v.2)

def reversePort (k : ℕ) (turn : Turn) (z : Pos) :=
  (turn (z.1,z.2/k) (z.2%k)).2

structure Turns (k : ℕ) (turn : Turn) : Prop where
  valid : ∀ z ∈ T.positions, ∀ d < k, (turn z d).1 ∈ T.positions ∧ (turn z d).2 < k
  inv : ∀ z ∈ T.positions, ∀ d < k, turn (turn z d).1 (turn z d).2 = (z,d)
  same : ∀ z ∈ T.positions, ∀ d < k, T.atPos (turn z d).1 = T.atPos z

end ViewTest
end General.Compressed
