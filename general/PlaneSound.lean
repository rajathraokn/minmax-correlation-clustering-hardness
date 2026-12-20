import ScalarProgram
import PlaneTarget
import PlaneLeading

/-! The bivariate theorem and hence the scalar outer test need no
geometric hypothesis. All fields used here are prime fields. -/
namespace General.Compressed.ClauseField
open LineTest Polynomial
set_option exponentiation.threshold 300

theorem graph_jets : GraphJets := by
  intro q m d prime ms small h c ne zero
  let P := LineTest.assemble c
  have b : Bounded P m := assemble_bounded c
  have size : m < Fintype.card (ZMod q) := by rwa [ZMod.card]
  have deg : (d+2)*m < Fintype.card (ZMod q) := by rwa [ZMod.card]
  refine ⟨{
    U := jetsOf P
    graph := fun o => (assemble_eval c h o).trans (zero o)
    low := jets_low P b
    top := ?_
    R := fun o i => (derivative^[i] P).map (translateAt o)
    along := ?_ }⟩
  · obtain ⟨⟨s,t⟩,nz⟩ := leading_point c size ne
    have unit : (P.natDegree.factorial : ZMod q) ≠ 0 := by
      rw [Ne,ZMod.natCast_eq_zero_iff,prime.out.dvd_factorial]
      exact not_le.mpr (b.z.trans_lt ms)
    refine ⟨P.natDegree,s,_,vertical P.leadingCoeff (b.xy _) s
      (P.natDegree.factorial : ZMod q),?_,fun u v => top_formula P (s,u) v⟩
    exact fun e => mul_ne_zero unit nz (congrFun e t)
  · intro o i z p hp vanish
    simpa only [Polynomial.map_map,restrictEq,affineRay] using
      jets_along P b deg o i z p hp vanish

theorem prime_test : PrimeBiTest 268 := prime_of_graph graph_jets

theorem scalar_sound {N a : ℕ} (h : 4 ≤ N) (ha : 128 ≤ a) : LineHyp a N := by
  let k := 5+a*2
  have hl := side_large h
  have pos : 0 < side N := by omega
  have hd := (degree_bounds _ _ hl (dim_small N)).1
  have hq := (Nat.le_add_left _ _).trans (scalar_bounds k h).2.1
  have large : side N ^ 268 ≤ scalarPrime k N :=
    (Nat.pow_le_pow_right pos (by unfold k; omega : 268 ≤ 16+k)).trans hq
  have big : 48 ≤ a := by omega
  refine line_of_repair h big (repair_of_planes h (planar_of_scalar_rows h big
    (rows_of_bivariate ?_ (prime_test _ _ _ hl hd large))))
  rw [ZMod.card]
  exact plane_room hl hd large

noncomputable def verifiedOuter (A C : ℕ) :=
  uniformOuter 128 A C fun φ => scalar_sound (padded_four A C φ) le_rfl

noncomputable def verifiedProgram {e d b : ℕ}
    (P : OnePassPlan (compilerPower (answerPower (5+128*2) e)) d b)
    (E : AcceptProgram (5+128*2) e P.A P.C) :
    ViewProgram P (verifiedOuter P.A P.C) :=
  scalarProgram (a := 128) P (fun φ => scalar_sound (padded_four P.A P.C φ) le_rfl) E

end General.Compressed.ClauseField
