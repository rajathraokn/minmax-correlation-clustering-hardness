import Descent

namespace General.Compressed

def base (b : ℕ) := ((2 * cutoff b + 1)^b)^(b+1) + (2 * cutoff b + 1)^(b*b)

def budget (b : ℕ) : ℕ → ℕ
  | 0 => base b
  | m+1 => base b + (2^(m+1)+1)^b * (2^m)^(b+1) + 2^m * budget b m

end General.Compressed
