import StarSource
import ShapeMachine

/-! From two possibly irregular uniform choices to the one-pass source. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure SampledData {K d b : ℕ} (P : OnePassPlan K (d+2) (b+3)) where
  m : CNF ℕ → ℕ
  δ : CNF ℕ → ℝ
  V : OuterTest m δ
  width : ∀ φ, m φ ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K
  error : ∀ φ, δ φ ≤ 1 / (Nat.log 2 (paddedSize P.A P.C φ) : ℝ)
  G : ∀ φ, StarGame (m φ)
  H : ∀ φ, StarShape (G φ)
  machine : StarPrimitives G
  shape : ShapeMachine H
  block : ∀ φ, (G φ).reads * (G φ).bits ≤ (Nat.log 2 (P.size φ))^b
  L : CNF ℕ → ℕ
  length : ∀ φ, L φ ≤ (Nat.log 2 (P.size φ))^d
  yes : ∀ φ, φ ∈ ThreeSAT → (H φ).Complete ((P.links V).test φ) (V.accept φ)
  no : ∀ φ, φ ∉ ThreeSAT → (H φ).Sound ((P.links V).test φ) (V.accept φ) (L φ)
    (1 / (8 * (Nat.log 2 (P.size φ) : ℝ)^2))
  pad : ∀ φ, φ ∉ ThreeSAT → L φ = 0 ∨
    ∀ i < ((P.links V).test φ).tapes, ∃ y : Cube (m φ), V.accept φ i (List.ofFn y) = true

namespace SampledData
variable {K d b : ℕ} {P : OnePassPlan K (d+2) (b+3)} (S : SampledData P)

theorem large (P : OnePassPlan K (d+2) (b+3)) (φ : CNF ℕ) :
    16 ≤ Nat.log 2 (P.size φ) := by
  rw [P.log_size]
  have h := stageRate_large P.A P.C 0 φ
  nlinarith

theorem positive (P : OnePassPlan K (d+2) (b+3)) (φ : CNF ℕ) :
    0 < Nat.log 2 (P.size φ) := lt_of_lt_of_le (by decide) (large P φ)

def regular : StarData P where
  m := S.m
  δ := S.δ
  V := S.V
  width := S.width
  error := S.error
  G φ := (S.H φ).expand _ (positive P φ)
  machine := (S.shape.expand S.machine (unary_log_two.comp P.size_poly) (positive P)).machine
  coins φ := Sampling.budget_pos (positive P φ)
    (let h := (S.H φ).rows (0,0); h.1.trans_le h.2)
  block φ := Sampling.width (large P φ) (S.block φ)
  L := S.L
  length := S.length
  yes φ h := (S.H φ).yes _ _ (positive P φ) (S.yes φ h)
  no φ h := (S.H φ).no _ _ (positive P φ)
    (Nat.mul_pos ((P.compact S.V).positive φ).2 ((P.links S.V).positive φ)) (S.no φ h)
  pad := S.pad

noncomputable def singleCopy : SingleCopy P.A P.C := S.regular.singleCopy

theorem source (K d b : ℕ)
    (build : ∀ P : OnePassPlan K (d+2) (b+3), Nonempty (SampledData P)) :
    ∃ A C, Nonempty (SingleCopy A C) :=
  StarData.source K d (b+3) fun P => (build P).map regular

end SampledData
end General.Compressed
