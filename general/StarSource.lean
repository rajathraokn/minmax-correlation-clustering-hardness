import StarData
import StarSound

/-! No row packing, common-label test, or composed decoder machine
is a hypothesis of this reduction. -/
namespace General.Compressed.StarData
variable {K d b : ℕ} {P : OnePassPlan K (d+2) b} (S : StarData P)

noncomputable def ingredients : Ingredients P :=
  S.data.ofProjection
    (fun φ h => StarGame.project_yes (P.links S.V) S.G P.A P.C (P.bitsNeeded S.m)
      φ (S.fits φ) (S.yes φ h))
    (fun φ h => StarGame.project_no (P.links S.V) S.G P.A P.C (P.bitsNeeded S.m)
      φ (S.fits φ) (lt_of_lt_of_le (by decide : 0 < 2) (rate P φ)) (S.no φ h))
    (fun φ h => (S.pad φ h).imp_left fun he => by
      change 2 * Nat.log 2 (P.size φ) * S.L φ = 0
      rw [he, Nat.mul_zero])

noncomputable def singleCopy : SingleCopy P.A P.C := S.ingredients.singleCopy

theorem source (K d b : ℕ) (build : ∀ P : OnePassPlan K (d+2) b, Nonempty (StarData P)) :
    ∃ A C, Nonempty (SingleCopy A C) :=
  one_pass_source K (d+2) b fun P => (build P).map ingredients

end General.Compressed.StarData
