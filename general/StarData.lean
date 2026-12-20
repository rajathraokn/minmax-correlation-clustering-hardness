import StarMachine
import StarProof
import ProjectData

/-! Uniform data before reversing the decoder. The list bound has exponent
d before reversal and d+2 afterwards. The whole row costs reads * bits. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

structure StarData {K d b : ℕ} (P : OnePassPlan K (d+2) b) where
  m : CNF ℕ → ℕ
  δ : CNF ℕ → ℝ
  V : OuterTest m δ
  width : ∀ φ, m φ ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K
  error : ∀ φ, δ φ ≤ 1 / (Nat.log 2 (paddedSize P.A P.C φ) : ℝ)
  G : ∀ φ, StarGame (m φ)
  machine : StarMachine G
  coins : ∀ φ, 0 < (G φ).coins
  block : ∀ φ, (G φ).reads * (G φ).bits ≤ (Nat.log 2 (P.size φ))^b
  L : CNF ℕ → ℕ
  length : ∀ φ, L φ ≤ (Nat.log 2 (P.size φ))^d
  yes : ∀ φ, φ ∈ ThreeSAT → (G φ).Complete ((P.links V).test φ) (V.accept φ)
  no : ∀ φ, φ ∉ ThreeSAT → (G φ).Sound ((P.links V).test φ) (V.accept φ) (L φ)
    (1 / (4 * (Nat.log 2 (P.size φ) : ℝ)^2))
  pad : ∀ φ, φ ∉ ThreeSAT → L φ = 0 ∨
    ∀ i < ((P.links V).test φ).tapes, ∃ y : Cube (m φ), V.accept φ i (List.ofFn y) = true

namespace StarData
variable {K d b : ℕ} {P : OnePassPlan K (d+2) b} (S : StarData P)

theorem rate (P : OnePassPlan K (d+2) b) (φ : CNF ℕ) : 2 ≤ Nat.log 2 (P.size φ) := by
  rw [P.log_size]
  have h := stageRate_large P.A P.C 0 φ
  nlinarith

theorem fits (φ : CNF ℕ) : (S.G φ).reads * (S.G φ).bits ≤ bitBudget P.A P.C φ := by
  have fit := list_final_fit φ P.base P.degree (s := 0) (Nat.zero_le _) (P.block_fit φ (S.block φ))
  have pos : 0 < wireDegree ((stageRate P.A P.C 0 φ)^(P.D+2)) :=
    (P.links S.V).positive φ
  rw [Nat.zero_add] at fit
  exact (Nat.le_mul_of_pos_left _ pos).trans fit

def data : DecoderData P where
  m := S.m
  δ := S.δ
  V := S.V
  width := S.width
  error := S.error
  I φ := (S.G φ).inner (bitBudget P.A P.C φ) (P.bitsNeeded S.m φ)
  machine := S.machine.compile (P.bitsNeeded_poly S.V.dim)
  pos φ := ⟨S.coins φ,(S.G φ).positive⟩
  symbol _ := rfl
  block := S.block
  L φ := 2 * Nat.log 2 (P.size φ) * S.L φ
  length φ := Decoder.Star.length_fit (rate P φ) (S.length φ)

end StarData
end General.Compressed
