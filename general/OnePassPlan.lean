import OuterTest
import PadLower

/-! Constants fixed once per construction. K bounds the outer circuit and
view length by log(N)^K. d and b are the decoder list and block exponents
in log(M), with M = 2^(r²). -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

structure OnePassPlan (K d b : ℕ) where
  A : ℕ
  C : ℕ
  D : ℕ
  base : 16^C ≤ A
  width : 4 ≤ C
  degree : 2*((D+3)*degreeExponent)+2 ≤ C
  list : 2*d ≤ D
  block : 2*b ≤ C/2
  rate : D + 3 ≤ C+1
  large : 2 * 16^(D+2) ≤ A
  symbols : (4*(C+1)+1)*K + 2*(D+4) + 6 ≤ A
  cover : ∀ φ : CNF ℕ, (Nat.log 2 (paddedSize A C φ))^K ≤ decoderSize A C 2 φ

namespace OnePassPlan
variable {K d b : ℕ} (P : OnePassPlan K d b)

def size := decoderSize P.A P.C 2

theorem size_poly : ComputableInPolyTime P.size encCNF encUnary :=
  decoderSize_poly (by have := P.width; omega)

theorem size_le (φ : CNF ℕ) : P.size φ ≤ (paddedSize P.A P.C φ)^256 :=
  decoderSize_le (by have := P.width; omega) φ

end OnePassPlan
end General.Compressed
