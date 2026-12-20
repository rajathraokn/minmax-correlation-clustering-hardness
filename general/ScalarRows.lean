import PlaneBudget

namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def rowBudget (d : ℕ) (ε : ℝ) := ε * noiseBudget d ε / 4

def PlaneRows (F : Type) [Field F] [Fintype F] [DecidableEq F] (n d : ℕ) (t ε : ℝ) : Prop :=
  ∀ (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n) (p : Set (Vec F n) → F → F),
    (∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L) →
    (∀ L ∈ lines F n, Low d (p L)) →
    LocalRows d (anchors f v p d t ε) (directionWeight v (kept f v p d t ε))
      ε (rowBudget d ε) (correct d t f v)

theorem planar_of_rows {t ε : ℝ} (he : 0 < ε) (large : 4 ≤ Fintype.card (Vec F n))
    (rate : 4 ≤ rowBudget d ε * ε^2 * Fintype.card F)
    (rows : PlaneRows F n d t ε) : Planar F n d t ε := by
  intro f v p hv hp _
  rw [show ε*noiseBudget d ε/2 = rowBudget d ε + rowBudget d ε by unfold rowBudget; ring]
  refine local_to_plane (by unfold rowBudget noiseBudget; positivity) ?_ (rows f v p hv hp)
  intro x hx
  have b := few_poor v hv f p he.le large x hx
  apply le_of_mul_le_mul_right _ (show 0 < (ε/2 * Fintype.card F)^2 by positivity)
  refine b.trans ?_
  have h := mul_le_mul_of_nonneg_right rate
    (show 0 ≤ (Fintype.card F : ℝ) * (Fintype.card (Vec F n) : ℝ)^2 by positivity)
  linarith only [h]

end General.Compressed.LineTest

namespace General.Compressed.ClauseField
open LineTest

theorem sampler_size {L d q a : ℕ} (hl : 2 ≤ L) (ha : 48 ≤ a)
    (hd : d ≤ L^10) (hq : L^(16+(5+a*2)) ≤ q) :
    128*(d+2)^3*(20*L)^5 ≤ q := by
  have pos : 0 < L := by omega
  have deg : d+2 ≤ L^11 := by
    have := Nat.pow_le_pow_right pos (by decide : 1 ≤ 10)
    rw [pow_one] at this
    have b := Nat.mul_le_mul_left (L^10) hl
    rw [show (11 : ℕ) = 10+1 from rfl,pow_succ]
    omega
  have b : 20 * L ≤ L^6 := calc
    _ ≤ L^5 * L := Nat.mul_le_mul_right _ (le_trans (by decide : 20 ≤ 2^5)
      (Nat.pow_le_pow_left hl _))
    _ = L^6 := (pow_succ L 5).symm
  calc
    _ ≤ L^7 * (L^11)^3 * (L^6)^5 := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hl 7) (Nat.pow_le_pow_left deg _))
      (Nat.pow_le_pow_left b _)
    _ ≤ q := by
      rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
      exact (Nat.pow_le_pow_right pos (by omega : 7+11*3+6*5 ≤ 16+(5+a*2))).trans hq

def ScalarRows (a N : ℕ) :=
  PlaneRows (Scalar (5+a*2) N) (dim N+1) (proofDegree (side N) (dim N))
    ((tolerance N)^8/2) (tolerance N)

theorem planar_of_scalar_rows {a N : ℕ} (h : 4 ≤ N) (ha : 48 ≤ a) (rowsOK : ScalarRows a N) :
    ScalarPlanar a N := by
  let k := 5+a*2
  have hl := side_large h
  have pos : 0 < side N := by omega
  have hq := (Nat.le_add_left _ _).trans (scalar_bounds k h).2.1
  have size := sampler_size hl ha (degree_bounds _ _ hl (dim_small N)).1 hq
  refine planar_of_rows (by unfold tolerance; positivity) ?_ ?_ rowsOK
  · simp only [Vec,Fintype.card_fun,Fintype.card_fin,ZMod.card]
    have big : 4 ≤ scalarPrime k N :=
      (Nat.pow_le_pow_left hl 2).trans ((Nat.pow_le_pow_right pos
        (by omega : 2 ≤ 16+k)).trans hq)
    exact big.trans (Nat.le_self_pow (by omega) _)
  · rw [ZMod.card]
    have b : 128*((proofDegree (side N) (dim N) : ℝ)+2)^3*(20*(side N : ℝ))^5 ≤
        scalarPrime k N := by exact_mod_cast size
    unfold rowBudget noiseBudget tolerance
    field_simp
    linarith only [b]

noncomputable def rowsOuter (a A C : ℕ) (ha : 48 ≤ a)
    (rowsOK : ∀ φ, ScalarRows a (paddedSize A C φ)) :=
  planarOuter a A C ha fun φ => planar_of_scalar_rows (padded_four A C φ) ha (rowsOK φ)

end General.Compressed.ClauseField
