import OnePassPlan
import FieldWidth
import PadFit

/-! Existence of a one-pass plan for all `K d b`, with constants that depend
only on `K d b` (never on the formula), together with convenience bounds. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

namespace OnePassPlan

theorem exists_plan (K d b : ℕ) : Nonempty (OnePassPlan K d b) := by
  -- the list exponent
  let D : ℕ := 2*d
  -- `C` is an additive sum of every lower bound it must meet
  let C : ℕ := (2*((D+3)*degreeExponent)+2) + 4 + 4*b + (D+2)
  obtain ⟨A₀, hA₀⟩ := pad_covers_large_A C K
  -- `A` is an additive sum of every lower bound it must meet
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 16^C + 2*16^(D+2) + ((4*(C+1)+1)*K + 2*(D+4) + 6) + A₀ :=
    ⟨_, rfl⟩
  have hC4 : 4 ≤ C := by omega
  have hCdeg : 2*((D+3)*degreeExponent)+2 ≤ C := by omega
  have hCb : 2*b ≤ C/2 := by omega
  have hCrate : D + 3 ≤ C+1 := by omega
  exact ⟨{
    A := A
    C := C
    D := D
    base := by rw [hA]; exact le_add_right (le_add_right (Nat.le_add_right _ _))
    width := hC4
    degree := hCdeg
    list := le_refl _
    block := hCb
    rate := hCrate
    large := by rw [hA]; exact le_add_right (le_add_right (Nat.le_add_left _ _))
    symbols := by rw [hA]; exact Nat.le_add_left _ _ |>.trans (Nat.le_add_right _ _)
    cover := fun φ => by
      have h := hA₀ A (by rw [hA]; exact Nat.le_add_left _ _) 2 φ (by norm_num)
      simpa [decoderSize] using h }⟩

variable {K d b : ℕ} (P : OnePassPlan K d b)

theorem symbol_fit (φ : CNF ℕ) (m : ℕ)
    (hm : m ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K) :
    Nat.log 2 (fieldSize m (2*listRate P.A P.C P.D φ)) + 1 ≤
      (stageRate P.A P.C 0 φ)^(P.C/2) :=
  field_width φ m hm P.width (P.symbols.trans (le_stageRate P.A P.C φ))

theorem log_size (φ : CNF ℕ) :
    Nat.log 2 (P.size φ) = (stageRate P.A P.C 0 φ)^2 :=
  decoderSize_log P.A P.C 2 φ

theorem list_fit (φ : CNF ℕ) {L : ℕ} (hL : L ≤ (Nat.log 2 (P.size φ))^d) :
    L ≤ (stageRate P.A P.C 0 φ)^P.D :=
  hL.trans (decoder_polylog_le P.list φ)

theorem block_fit (φ : CNF ℕ) {w : ℕ} (hw : w ≤ (Nat.log 2 (P.size φ))^b) :
    w ≤ (stageRate P.A P.C 0 φ)^(P.C/2) :=
  hw.trans (decoder_polylog_le P.block φ)

end OnePassPlan
end General.Compressed

