import ViewRepair

/-! Expand each query into all coordinates of a codeword.
The proof location and coordinate are paired, even for repeated queries. -/
namespace General.Compressed

def Separated {B D : Type} [DecidableEq D] (k : ℕ) (code : B → ℕ → D) (η : ℝ) : Prop :=
  ∀ a b, a ≠ b →
    (((Finset.range k).filter (fun t => code a t = code b t)).card : ℝ) ≤ η^2 * k

namespace ViewTest
variable {m : ℕ} (T : ViewTest m)

def expand (k : ℕ) (code : Cube m → ℕ → Cube m) : ViewTest m where
  tapes := T.tapes
  slots := T.slots * k
  query i u := Nat.pair (T.query i (u / k)) (u % k)
  answer i u x := code (T.answer i (u / k) x) (u % k)

def positions := (Finset.range T.tapes) ×ˢ (Finset.range T.slots)
def atPos (p : ℕ × ℕ) := T.query p.1 p.2
def proposed (v : ℕ → Cube m) (p : ℕ × ℕ) := T.answer p.1 p.2 (v p.1)

def score (p v : ℕ → Cube m) : ℝ :=
  (((List.range T.tapes).map fun i => T.hits p i (v i)).sum : ℝ)

end ViewTest
end General.Compressed
