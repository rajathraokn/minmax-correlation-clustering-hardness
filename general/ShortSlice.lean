import Decoder
import LocalVerifier

/-! A packed view starts with the claimed symbol, followed by one
fixed-width block for each incident port. All unused bits are false. -/
namespace General.Compressed

def shortSlice (n start width : ℕ) (w : Point) : Cube n :=
  fun i => if i.val < width then w.getD (start+i.val) false else false

def Short {n : ℕ} (width : ℕ) (x : Cube n) : Prop :=
  ∀ i : Fin n, width ≤ i.val → x i = false

end General.Compressed
