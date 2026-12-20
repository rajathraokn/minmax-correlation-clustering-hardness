import BlockMachine
import BlockNo

/-! Connect the scalar block calculation with the actual regularized
tape-slot decoder. The routing and outer block positions are unchanged. -/
namespace General.Compressed.ClauseField.BlockPlan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option exponentiation.threshold 1700
set_option maxHeartbeats 1300000
variable (P : BlockPlan)

theorem error_le (φ : CNF ℕ) :
    1 / (side (gridSize P φ) : ℝ) ≤ 1 / (Nat.log 2 (P.size φ) : ℝ) := by
  have t := inner_large P φ
  apply one_div_le_one_div_of_le
  · exact_mod_cast (show 0 < Nat.log 2 (P.size φ) by omega)
  · exact_mod_cast (show Nat.log 2 (P.size φ) ≤ side (gridSize P φ) by
      unfold gridSize
      rw [inner_log]
      omega)

noncomputable def installed (φ : CNF ℕ) :=
  (P.links (verifiedOuter P.A P.C)).install (inner P) φ

theorem installed_eq (φ : CNF ℕ) :
    replaceLocal (installed P φ) (gridSize P φ) (bits P φ) ((verifiedFirst P).build φ) =
      installed P φ := by
  dsimp only [installed,Wiring.install,inner,raw,replaceLocal,input,localInput,instanceAt,
    coins,reads,n,q,slices,BlockInput.tapes,BlockInput.slots]

theorem spec (φ : CNF ℕ) :
    ∀ i < ((P.links (verifiedOuter P.A P.C)).test φ).tapes,
      NandCode.Witness ((verifiedFirst P).build φ i) (bits P φ) (scalarWidth P.A P.C φ+1)
        (scalarWidth P.A P.C φ) ((P.links (verifiedOuter P.A P.C)).test φ)
        ((verifiedOuter P.A P.C).accept φ) i :=
  fun i hi => ((verifiedFirst P).build_spec φ i hi).2

theorem yes (φ : CNF ℕ) :
    (installed P φ).ProjectYes ((P.links (verifiedOuter P.A P.C)).test φ)
      ((verifiedOuter P.A P.C).accept φ) (block P φ) := by
  rw [← installed_eq P φ]
  exact projects_yes _ _ _ (gridSize P φ) (bits P φ) ((verifiedFirst P).build φ)
    (fit P φ) (valid P φ) (spec P φ)

theorem no (φ : CNF ℕ) :
    (installed P φ).ProjectSound ((P.links (verifiedOuter P.A P.C)).test φ)
      ((verifiedOuter P.A P.C).accept φ) ((side (P.size φ ^ 2))^257)
        (1 / (Nat.log 2 (P.size φ) : ℝ)) := by
  rw [← installed_eq P φ]
  exact projects_no _ _ _ (gridSize P φ) (bits P φ) ((verifiedFirst P).build φ)
    (large P φ) (symbol_bound P φ) (fit P φ) (error_le P φ) (valid P φ) (spec P φ)

end General.Compressed.ClauseField.BlockPlan
