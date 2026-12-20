import StarGame

/-! A row stores only the concatenation of the old left labels.
The claimed projection and decoded value are recovered from read zero. -/
namespace General.Compressed.StarGame
variable {m : ℕ} (G : StarGame m)

def part (w : Point) (s : ℕ) : Cube G.bits :=
  shortSlice G.bits (s * G.bits) G.bits w

def extend (n : ℕ) (u : Cube G.bits) : Cube n :=
  shortSlice n 0 G.bits (List.ofFn u)

def inner (n symbol : ℕ) : Inner m n where
  coins := G.coins
  reads := G.reads
  symbol := symbol
  width := G.reads * G.bits
  query := G.query
  answer _ _ s x := G.extend n (G.part (List.ofFn x) s)
  decode p r x := G.decode p r (G.part (List.ofFn x))

theorem part_extend {n : ℕ} (fit : G.bits ≤ n) (x : Cube G.bits) :
    G.part (List.ofFn (G.extend n x)) 0 = x := by
  funext j
  simp only [part, shortSlice, Nat.zero_mul, Nat.zero_add, ite_eq_left j.isLt]
  rw [getD_ofFn_lt _ _ (j.isLt.trans_le fit)]
  simp only [extend, shortSlice, ite_eq_left j.isLt, Nat.zero_add]
  exact getD_ofFn_lt x _ j.isLt

end General.Compressed.StarGame
