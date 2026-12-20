import DecodeGuard

/-! The inner counts are uniform in the original encoded formula.
The CNF generated for a particular tape affects the requested points
but never the count of coins, the read count or the block width. -/
namespace General.Compressed.ClauseField.BlockPlan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option exponentiation.threshold 1700
variable (P : BlockPlan)

noncomputable def gridSize (φ : CNF ℕ) := P.size φ ^ 2
noncomputable def q (φ : CNF ℕ) := scalarPrime 261 (gridSize P φ)
noncomputable def n (φ : CNF ℕ) := dim (gridSize P φ) + 1
noncomputable def slices (φ : CNF ℕ) := rows 261 (gridSize P φ)
noncomputable def coins (φ : CNF ℕ) := tapesN (q P φ) (n P φ)
noncomputable def reads (φ : CNF ℕ) := slices P φ * q P φ
noncomputable def block (φ : CNF ℕ) := width (q P φ)
noncomputable def bits := P.bitsNeeded (scalarWidth P.A P.C)

theorem large (φ : CNF ℕ) : 4 ≤ gridSize P φ := by
  have : 8 ≤ P.size φ := (Nat.pow_le_pow_right (by decide : 0 < 2) (inner_large P φ)).trans
    (Nat.pow_log_le_self _ (by unfold OnePassPlan.size decoderSize; positivity))
  unfold gridSize
  nlinarith

theorem q_pos (φ : CNF ℕ) : 0 < q P φ :=
  (primeFact 261 (gridSize P φ)).out.pos

theorem positive (φ : CNF ℕ) : 0 < coins P φ ∧ 0 < reads P φ := by
  have pos := q_pos P φ
  have h := side_large (large P φ)
  have hl : 0 < side (gridSize P φ) := by omega
  unfold coins tapesN reads slices rows
  constructor <;> positivity

theorem grid_time : ComputableInPolyTime (gridSize P) encCNF encUnary :=
  (unary_pow 2).comp P.size_poly

theorem side_poly : ComputableInPolyTime (fun φ => side (gridSize P φ)) encCNF encUnary :=
  unary_log_two.comp (grid_time P)

theorem dim_poly : ComputableInPolyTime (fun φ => dim (gridSize P φ)) encCNF encUnary :=
  unary_add' (unary_div' (side_poly P) (unary_log_two.comp (side_poly P))) (const 1)

theorem slices_time : ComputableInPolyTime (slices P) encCNF encUnary :=
  (unary_pow (16+261)).comp (side_poly P)

theorem q_time : ComputableInPolyTime (q P) encCNF encUnary :=
  fieldSize_poly (unary_mul' (const 2) (slices_time P)) (const 0)

theorem space_time : ComputableInPolyTime (fun φ => q P φ ^ n P φ) encCNF encUnary := by
  have b : PolyBounded (fun φ => (encCNF φ).length) (gridSize P) := by
    simpa using (grid_time P).polyBounded_length
  exact power_time (q_time P) (unary_add' (dim_poly P) (const 1)) (q_pos P)
    ((b.pow (6*(19+261))).mono fun φ => point_count (large P φ)
      (scalar_bounds 261 (large P φ)).2.2)

theorem coins_time : ComputableInPolyTime (coins P) encCNF encUnary :=
  unary_mul' (space_time P) (unary_mul' (space_time P) (space_time P))

theorem reads_time : ComputableInPolyTime (reads P) encCNF encUnary :=
  unary_mul' (slices_time P) (q_time P)

theorem block_time : ComputableInPolyTime (block P) encCNF encUnary :=
  width_time (q_time P)

theorem bits_time : ComputableInPolyTime (bits P) encCNF encUnary :=
  P.bitsNeeded_poly (verifiedOuter P.A P.C).dim

noncomputable def instanceAt (z : TapeKey) := NandCode.formula ((verifiedFirst P).build z.1 z.2)

theorem instance_time : ComputableInPolyTime (instanceAt P) encTapeKey encCNF :=
  NandCode.formula_time.comp (verifiedFirst P).build_time

end General.Compressed.ClauseField.BlockPlan
