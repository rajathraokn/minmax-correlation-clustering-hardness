import ScalarQuery
import LineRepair

/-! Numerical reduction from the outer verifier to one correction
statement. The bound a ≥ 48 is only for the already verified losses.
A stronger requirement on a may be needed inside the correction proof. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Finset

theorem scalar_losses {L q d a : ℕ} (hl : 2 ≤ L) (ha : 48 ≤ a)
    (hd : d ≤ L^10) (hq : L^(16+(5+a*2)) ≤ q) :
    8*d*(20*L)^17 ≤ q ∧ 800*L^2 ≤ q ∧ 800*L^2 ≤ L^a := by
  have pos : 0 < L := by omega
  have small : 800*L^2 ≤ L^a := calc
    _ ≤ L^10 * L^2 := Nat.mul_le_mul_right _ (le_trans (by decide : 800 ≤ 2^10)
      (Nat.pow_le_pow_left hl _))
    _ ≤ L^a := by rw [← pow_add]; exact Nat.pow_le_pow_right pos (by omega)
  refine ⟨?_,small.trans ((Nat.pow_le_pow_right pos (by omega : a ≤ 16+(5+a*2))).trans hq),small⟩
  have b : 20 * L ≤ L^6 := calc
    _ ≤ L^5 * L := Nat.mul_le_mul_right _ (le_trans (by decide : 20 ≤ 2^5)
      (Nat.pow_le_pow_left hl _))
    _ = L^6 := (pow_succ L 5).symm
  calc
    _ ≤ L^3 * L^10 * (L^6)^17 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hl 3) hd) (Nat.pow_le_pow_left b _)
    _ ≤ q := by
      rw [← pow_mul,← pow_add,← pow_add]
      exact (Nat.pow_le_pow_right pos (by omega : 3+10+6*17 ≤ 16+(5+a*2))).trans hq

noncomputable def tolerance (N : ℕ) := 1 / (20 * (side N : ℝ))

def ScalarRepair (a N : ℕ) :=
  Repair (Scalar (5+a*2) N) (dim N+1) (proofDegree (side N) (dim N))
    ((tolerance N)^8/2) (tolerance N)

theorem line_of_repair {N a : ℕ} (h : 4 ≤ N) (ha : 48 ≤ a)
    (repair : ScalarRepair a N) : LineHyp a N := by
  let k := 5+a*2
  have hl := side_large h
  have hq := (Nat.le_add_left _ _).trans (scalar_bounds k h).2.1
  obtain ⟨r,b,s⟩ := scalar_losses hl ha (degree_bounds _ _ hl (dim_small N)).1 hq
  have l : (2 : ℝ) ≤ side N := by exact_mod_cast hl
  have pos : (0 : ℝ) < side N := by linarith
  have e : 0 < tolerance N := by unfold tolerance; positivity
  have u : tolerance N ≤ 1/2 := by
    unfold tolerance
    field_simp
    linarith
  have v : tolerance N ≤ 1 := by linarith
  refine geometric_of_repair ?_ (by positivity) ?_ v ?_ ?_ ?_ ?_ ?_ repair
  · exact ⟨fun _ => 1,mem_erase.mpr ⟨fun he => one_ne_zero (congrFun he 0),mem_univ _⟩⟩
  · have := pow_le_of_le_one e.le v (by decide : 8 ≠ 0)
    linarith
  · nlinarith
  · rw [ZMod.card]
    have rr : 8 * (proofDegree (side N) (dim N) : ℝ) * (20 * (side N : ℝ))^17 ≤
        scalarPrime k N := by exact_mod_cast r
    unfold tolerance
    field_simp
    linarith only [rr]
  · rw [ZMod.card]
    have bb : 800 * (side N : ℝ)^2 ≤ scalarPrime k N := by exact_mod_cast b
    have pq : 0 < (scalarPrime (5+a*2) N : ℝ) := by exact_mod_cast (primeFact _ _).out.pos
    unfold tolerance
    field_simp
    linarith only [bb]
  · have ss : 800 * (side N : ℝ)^2 ≤ (side N : ℝ)^a := by exact_mod_cast s
    unfold tolerance
    field_simp
    linarith only [ss]
  · unfold tolerance
    field_simp
    norm_num

noncomputable def repairedOuter (a A C : ℕ) (ha : 48 ≤ a)
    (repair : ∀ φ, ScalarRepair a (paddedSize A C φ)) :=
  uniformOuter a A C fun φ => line_of_repair (padded_four A C φ) ha (repair φ)

end General.Compressed.ClauseField
