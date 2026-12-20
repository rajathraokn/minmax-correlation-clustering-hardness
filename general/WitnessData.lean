import VisibleBound
import StarSource

/-! Drop the auxiliary symbols before packing rows. We retain all slots,
including repeated queries. Only the number of row coins increases. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM Finset

structure WitnessData {K d b : ℕ} (P : OnePassPlan K (d+2) b) where
  m : CNF ℕ → ℕ
  δ : CNF ℕ → ℝ
  V : OuterTest m δ
  width : ∀ φ, m φ ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K
  error : ∀ φ, δ φ ≤ 1 / (Nat.log 2 (paddedSize P.A P.C φ) : ℝ)
  G : ∀ φ, StarGame (m φ)
  machine : StarPrimitives G
  coins : ∀ φ, 0 < (G φ).coins
  block : ∀ φ, (G φ).reads * (G φ).bits ≤ (Nat.log 2 (P.size φ))^b
  L : CNF ℕ → ℕ
  length : ∀ φ, L φ ≤ (Nat.log 2 (P.size φ))^d
  R : CNF ℕ → ℕ
  k : CNF ℕ → ℕ
  copies : ∀ φ, 0 < R φ
  time : ComputableInPolyTime R encCNF encUnary
  aux : ∀ φ, k φ ≤ ((P.links V).test φ).slots * R φ
  c : CNF ℕ → ℕ → NandCode
  spec : ∀ φ, ∀ i < ((P.links V).test φ).tapes, NandCode.Witness (c φ i)
    (P.bitsNeeded m φ) (R φ) (k φ) ((P.links V).test φ) (V.accept φ) i
  yes : ∀ φ, φ ∈ ThreeSAT → ∀ i < ((P.links V).test φ).tapes, ∀ y : NandCode.Solution (c φ i),
    ∃ (l : ℕ → Cube (G φ).bits) (f : ℕ → Cube (G φ).height),
      ∀ j < ((P.links V).test φ).slots * R φ + k φ, ∀ r < (G φ).coins, ∀ s < (G φ).reads,
        let a := l ((G φ).query (i,j) r s)
        (G φ).projection (i,j) r s a = some (f ((G φ).center (i,j) r)) ∧
          (G φ).value (i,j) r s a = some (NandCode.symbol (P.bitsNeeded m φ) y j)
  no : ∀ φ, φ ∉ ThreeSAT → ∀ i < ((P.links V).test φ).tapes,
    ∀ (l : ℕ → Cube (G φ).bits) (f : ℕ → Cube (G φ).height),
      ∃ S : Finset (NandCode.Solution (c φ i)), S.card ≤ L φ ∧
        (∑ j ∈ range (((P.links V).test φ).slots * R φ + k φ), ∑ r ∈ range (G φ).coins,
          ∑ s ∈ range (G φ).reads, (G φ).circuitCost (i := i) (c := c φ)
            (P.bitsNeeded m φ) l f S j r s) ≤ 1 / (8 * (Nat.log 2 (P.size φ) : ℝ)^2) *
          (((G φ).coins * (G φ).reads * (((P.links V).test φ).slots * R φ + k φ) : ℕ) : ℝ)
  pad : ∀ φ, φ ∉ ThreeSAT → L φ = 0 ∨
    ∀ i < ((P.links V).test φ).tapes, Nonempty (NandCode.Solution (c φ i))

namespace WitnessData
variable {K d b : ℕ} {P : OnePassPlan K (d+2) b} (S : WitnessData P)

def restrict : StarData P where
  m := S.m
  δ := S.δ
  V := S.V
  width := S.width
  error := S.error
  G φ := (S.G φ).visible (S.R φ)
  machine := (S.machine.visible S.time).machine
  coins φ := Nat.mul_pos (S.copies φ) (S.coins φ)
  block := S.block
  L := S.L
  length := S.length
  yes φ h := (S.G φ).visible_yes _ (S.coins φ) (S.spec φ) (S.yes φ h)
  no φ h := by
    have eq (z : ℝ) : 1 / (4*z^2) = 2 * (1 / (8*z^2)) := by
      by_cases hz : z = 0
      · simp [hz]
      · field_simp
        ring
    rw [eq]
    exact (S.G φ).visible_no _ (by positivity) (S.aux φ) (S.spec φ) (S.no φ h)
  pad φ h := (S.pad φ h).imp_right fun pad i hi => by
    obtain ⟨x⟩ := pad i hi
    obtain ⟨y,_⟩ := (S.spec φ i hi).backward x
    exact ⟨y.val,y.property⟩

noncomputable def singleCopy : SingleCopy P.A P.C := S.restrict.singleCopy

end WitnessData
end General.Compressed
