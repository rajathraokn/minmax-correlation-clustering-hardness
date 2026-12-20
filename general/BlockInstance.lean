import BlockUniform
import DecodeSchedule

/-! All counts depend only on the original instance. Correctness is
needed for legal outer tapes, while the machine is total on all inputs. -/
namespace General.Compressed.ClauseField.BlockPlan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option exponentiation.threshold 1700
set_option maxHeartbeats 1300000
variable (P : BlockPlan)

noncomputable def input (φ : CNF ℕ) (i : ℕ) : BlockInput :=
  ⟨instanceAt P (φ,i),side (gridSize P φ),dim (gridSize P φ),q P φ,slices P φ,bits P φ,
    scalarWidth P.A P.C φ+1⟩

theorem side_pos (φ : CNF ℕ) : 0 < side (gridSize P φ) :=
  lt_of_lt_of_le (by decide : 0 < 2) (side_large (large P φ))

theorem cap_time : ComputableInPolyTime (fun φ => side (gridSize P φ) ^ dim (gridSize P φ))
    encCNF encUnary := by
  have b : PolyBounded (fun φ => (encCNF φ).length) (gridSize P) := by
    simpa using (grid_time P).polyBounded_length
  exact power_time (side_poly P) (dim_poly P) (side_pos P) ((b.pow 6).mono fun φ =>
    (Nat.pow_le_pow_right (side_pos P φ) (Nat.le_succ _)).trans (side_power (large P φ)))

theorem uniform : BlockInput.Uniform encTapeKey (fun z => input P z.1 z.2) := by
  have p := fst encCNF encUnary
  exact ⟨instance_time P,(side_poly P).comp p,(dim_poly P).comp p,(q_time P).comp p,
    (slices_time P).comp p,(bits_time P).comp p,
    unary_add' ((verifiedOuter P.A P.C).dim.comp p) (const 1),
    fun z => side_pos P z.1,fun z => q_pos P z.1,(cap_time P).comp p,(space_time P).comp p⟩

theorem fit (φ : CNF ℕ) : block P φ ≤ bitBudget P.A P.C φ := by
  have hb : block P φ ≤ (stageRate P.A P.C 0 φ)^(P.C/2) :=
    P.block_fit φ (inner_budget P φ).2
  simpa only [Nat.mul_zero,Nat.add_zero] using
    list_final_fit φ P.base P.degree hb (Nat.zero_le _)

theorem symbol_bound (φ : CNF ℕ) : bits P φ ≤ side (gridSize P φ)^5 :=
  (inner_symbol P φ).trans (Nat.le_self_pow (by decide) _)

theorem valid (φ : CNF ℕ) (i : ℕ) (hi : i < ((P.links (verifiedOuter P.A P.C)).test φ).tapes) :
    (input P φ i).Valid := by
  have h := large P φ
  have bound : side (gridSize P φ)^16 < q P φ := by
    have le : side (gridSize P φ)^16 ≤ rows 261 (gridSize P φ) :=
      Nat.pow_le_pow_right (side_pos P φ) (Nat.le_add_right _ _)
    exact lt_of_le_of_lt le ((Nat.lt_add_of_pos_left (by omega : 0 < 3+dim (gridSize P φ))).trans_le
      (scalar_bounds 261 h).2.1)
  obtain ⟨room,col⟩ := node_space h (symbol_bound P φ) 261
  refine ⟨inner_grid P φ i hi,(scalar_bounds 261 h).1,room,?_,?_⟩
  · exact lt_of_le_of_lt (((degree_bounds _ _ (side_large h) (dim_small _)).1).trans
      (Nat.pow_le_pow_right (side_pos P φ) (by decide : 10 ≤ 16))) bound
  · simp only [Read,Fintype.card_sum,Fintype.card_fin] at col
    exact col.trans_lt bound

end General.Compressed.ClauseField.BlockPlan
