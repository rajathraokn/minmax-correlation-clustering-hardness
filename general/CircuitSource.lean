import CircuitAverage

/-! All numerical, packing and decoder composition steps together.
The old graph machine must still be constructed for the padded circuits. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure CircuitSource {K d b : ℕ} (P : OnePassPlan K (d+2) (b+3)) where
  m : CNF ℕ → ℕ
  δ : CNF ℕ → ℝ
  V : OuterTest m δ
  width : ∀ φ, m φ ≤ (Nat.log 2 (paddedSize P.A P.C φ))^K
  error : ∀ φ, δ φ ≤ 1 / (Nat.log 2 (paddedSize P.A P.C φ) : ℝ)
  R : CNF ℕ → ℕ
  k : CNF ℕ → ℕ
  copies : ∀ φ, 0 < R φ
  aux : ∀ φ, k φ ≤ ((P.links V).test φ).slots * R φ
  F : FirstCircuit P V R k
  G : ∀ φ, StarGame (m φ)
  H : ∀ φ, StarShape (G φ)
  machine : StarPrimitives G
  shape : ShapeMachine H
  block : ∀ φ, (G φ).reads * (G φ).bits ≤ (Nat.log 2 (P.size φ))^b
  L : CNF ℕ → ℕ
  length : ∀ φ, L φ ≤ (Nat.log 2 (P.size φ))^d
  yes : ∀ φ, φ ∈ ThreeSAT → ∀ i < ((P.links V).test φ).tapes,
    ∀ y : NandCode.Solution (F.build φ i),
    ∃ (l : ℕ → Cube (G φ).bits) (f : ℕ → Cube (G φ).height),
      ∀ j < ((P.links V).test φ).slots * R φ + k φ, ∀ r < (H φ).count (i,j),
      ∀ s < (H φ).degree (i,(G φ).center (i,j) r),
        let a := l ((G φ).query (i,j) r s)
        (G φ).projection (i,j) r s a = some (f ((G φ).center (i,j) r)) ∧
          (G φ).value (i,j) r s a = some (NandCode.symbol (P.bitsNeeded m φ) y j)
  no : ∀ φ, φ ∉ ThreeSAT → ∀ i < ((P.links V).test φ).tapes,
    ∀ (l : ℕ → Cube (G φ).bits) (f : ℕ → Cube (G φ).height),
      ∃ S : Finset (NandCode.Solution (F.build φ i)), S.card ≤ L φ ∧
        (H φ).circuitAverage (c := F.build φ) (i := i)
          (((P.links V).test φ).slots * R φ + k φ) (P.bitsNeeded m φ) l f S ≤
          1 / (32 * (Nat.log 2 (P.size φ) : ℝ)^2)
  pad : ∀ φ, φ ∉ ThreeSAT → L φ = 0 ∨
    ∀ i < ((P.links V).test φ).tapes, ∃ y : Cube (m φ), V.accept φ i (List.ofFn y) = true

namespace CircuitSource
variable {K d b : ℕ} {P : OnePassPlan K (d+2) (b+3)} (S : CircuitSource P)

theorem rate (P : OnePassPlan K (d+2) (b+3)) (φ : CNF ℕ) :
    0 < 2 * Nat.log 2 (P.size φ) := Nat.mul_pos (by decide) (SampledData.positive P φ)

theorem fit (φ : CNF ℕ) :
    Sampling.budget (2 * Nat.log 2 (P.size φ)) (S.G φ).reads * (S.G φ).bits ≤
      (Nat.log 2 (P.size φ))^(b+3) := by
  let t := Nat.log 2 (P.size φ)
  have ht : 64 ≤ t := by
    unfold t
    rw [P.log_size]
    have := stageRate_large P.A P.C 0 φ
    nlinarith
  calc _ = 64 * t^2 * ((S.G φ).reads * (S.G φ).bits) := by
            unfold Sampling.budget t
            ring
       _ ≤ t * t^2 * t^b := Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) (S.block φ)
       _ = _ := by unfold t; ring

noncomputable def witness : WitnessData P where
  m := S.m
  δ := S.δ
  V := S.V
  width := S.width
  error := S.error
  G φ := (S.H φ).expand _ (rate P φ)
  machine := S.shape.expand S.machine (unary_mul' (const 2) (unary_log_two.comp P.size_poly))
    (rate P)
  coins φ := Sampling.budget_pos (rate P φ)
    (let h := (S.H φ).rows (0,0); h.1.trans_le h.2)
  block := S.fit
  L := S.L
  length := S.length
  R := S.R
  k := S.k
  copies := S.copies
  time := S.F.copies
  aux := S.aux
  c := S.F.build
  spec φ i hi := (S.F.build_spec φ i hi).2
  yes φ h i hi y := by
    obtain ⟨l,f,hf⟩ := S.yes φ h i hi y
    exact ⟨l,f,fun j hj r _ s _ =>
      hf j hj _ (Nat.mod_lt r ((S.H φ).rows _).1) _ (Nat.mod_lt s ((S.H φ).edges _).1)⟩
  no φ h i hi l f := by
    obtain ⟨B,hB,hb⟩ := S.no φ h i hi l f
    have slots : 0 < ((P.links S.V).test φ).slots :=
      Nat.mul_pos ((P.compact S.V).positive φ).2 ((P.links S.V).positive φ)
    have hn := lt_of_lt_of_le (Nat.mul_pos slots (S.copies φ)) (Nat.le_add_right _ (S.k φ))
    exact ⟨B,hB,(S.H φ).circuit_bound (c := S.F.build φ) (i := i) hn
      (SampledData.positive P φ) (P.bitsNeeded S.m φ) l f B hb⟩
  pad φ h := (S.pad φ h).imp_right fun pad i hi => by
    obtain ⟨y,hy⟩ := pad i hi
    obtain ⟨x,_⟩ := (S.F.build_spec φ i hi).2.forward ⟨y,hy⟩
    exact ⟨x⟩

noncomputable def ingredients : Ingredients P := S.witness.restrict.ingredients

noncomputable def singleCopy : SingleCopy P.A P.C := S.ingredients.singleCopy

theorem source (K d b : ℕ)
    (build : ∀ P : OnePassPlan K (d+2) (b+3), Nonempty (CircuitSource P)) :
    ∃ A C, Nonempty (SingleCopy A C) :=
  one_pass_source K (d+2) (b+3) fun P => (build P).map ingredients

end CircuitSource
end General.Compressed
