import PlaneList

/-! A constant inverse derivative suffices. One step improves agreement
with every simple branch through the point by one power of X.
Only the first d coefficients after the common constant are needed. -/
namespace General.Compressed.LineTest
open Polynomial
variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

noncomputable def liftRoot (P : R[X]) (c a : R) : ℕ → R
  | 0 => c
  | k+1 => let u := liftRoot P c a k; u - a * P.eval u

theorem lift_map (φ : R →+* S) (P : R[X]) (c a : R) (k : ℕ) :
    φ (liftRoot P c a k) = liftRoot (P.map φ) (φ c) (φ a) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [liftRoot,map_sub,map_mul,← eval_map_apply,ih]

theorem lift_close (P : F[X][X]) (g : F[X]) (c a : F)
    (root : P.eval g = 0) (center : g.eval 0 = c)
    (simple : a * (P.derivative.eval g).eval 0 = 1) (k : ℕ) :
    X^(k+1) ∣ liftRoot P (C c) (C a) k - g := by
  obtain ⟨Q,hQ⟩ := dvd_iff_isRoot.mpr (show IsRoot P g from root)
  have slope : a * (Q.eval g).eval 0 = 1 := by
    simpa [hQ,derivative_mul] using simple
  induction k with
  | zero =>
    rw [pow_one,liftRoot,X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_C,center,sub_self]
  | succ k ih =>
    let u := liftRoot P (C c) (C a) k
    have div : X ∣ u-g := dvd_trans (dvd_pow_self _ (Nat.succ_ne_zero k)) ih
    have delta := dvd_trans div (sub_dvd_eval_sub u g Q)
    rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,sub_eq_zero] at delta
    have vanish : X ∣ 1 - C a * Q.eval u := by
      rw [X_dvd_iff,coeff_zero_eq_eval_zero,eval_sub,eval_one,eval_mul,eval_C,delta,slope,sub_self]
    change X^(k+1+1) ∣ u - C a * P.eval u - g
    rw [pow_succ,show P.eval u = (u-g) * Q.eval u by rw [hQ,eval_mul,eval_sub,eval_X,eval_C],
      show u-C a*((u-g)*Q.eval u)-g = (u-g)*(1-C a*Q.eval u) by ring]
    exact mul_dvd_mul ih vanish

theorem lift_coeff (P : F[X][X]) (g : F[X]) (c a : F)
    (root : P.eval g = 0) (center : g.eval 0 = c)
    (simple : a * (P.derivative.eval g).eval 0 = 1) {k i : ℕ} (hi : i ≤ k) :
    (liftRoot P (C c) (C a) k).coeff i = g.coeff i := by
  have e := X_pow_dvd_iff.mp (lift_close P g c a root center simple k) i (Nat.lt_succ_of_le hi)
  rwa [coeff_sub,sub_eq_zero] at e

end General.Compressed.LineTest
