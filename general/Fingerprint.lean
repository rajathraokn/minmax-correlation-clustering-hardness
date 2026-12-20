import Coordinate
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots

/-! A concrete Reed-Solomon fingerprint of `m`-bit words: the word is read as a
polynomial of degree below `m` over `ZMod p` and evaluated at every point of `range p`.
Two distinct words agree on at most `m` coordinates. -/
namespace General.Compressed

def residue (p t : ℕ) (w : Point) : ℕ :=
  w.foldr (fun b n => ((if b then 1 else 0) + t * n) % p) 0

def fingerprint {m : ℕ} (p : ℕ) (x : Cube m) (t : ℕ) := residue p t (List.ofFn x)

theorem residue_lt {p : ℕ} (hp : 0 < p) (t : ℕ) (w : Point) : residue p t w < p := by
  cases w with
  | nil => simpa [residue] using hp
  | cons b w => exact Nat.mod_lt _ hp

open Polynomial

namespace Fingerprint

/-- The polynomial `∑ wᵢ Xⁱ` of a bit word, built recursively. -/
noncomputable def poly (R : Type) [CommRing R] : List Bool → R[X]
  | [] => 0
  | b :: w => C (if b then 1 else 0) + X * poly R w

theorem poly_cons (R : Type) [CommRing R] (b : Bool) (w : List Bool) :
    poly R (b :: w) = C (if b then 1 else 0) + X * poly R w := rfl

theorem natDegree_poly (R : Type) [CommRing R] (w : List Bool) :
    (poly R w).natDegree ≤ w.length := by
  induction w with
  | nil => simp [poly]
  | cons b w ih =>
    rw [poly_cons]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · rw [natDegree_C]
      omega
    · refine (natDegree_mul_le).trans ?_
      have := natDegree_X_le (R := R)
      simp only [List.length_cons]
      omega

theorem coeff_poly_zero (R : Type) [CommRing R] (b : Bool) (w : List Bool) :
    (poly R (b :: w)).coeff 0 = if b then 1 else 0 := by
  rw [poly_cons, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]

theorem coeff_poly_succ (R : Type) [CommRing R] (b : Bool) (w : List Bool) (n : ℕ) :
    (poly R (b :: w)).coeff (n + 1) = (poly R w).coeff n := by
  rw [poly_cons, coeff_add, coeff_C, coeff_X_mul]
  simp

theorem poly_injective (R : Type) [CommRing R] [Nontrivial R] :
    ∀ (v w : List Bool), v.length = w.length → poly R v = poly R w → v = w
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: v, b :: w, hl, he => by
    have h0 := congrArg (fun q => q.coeff 0) he
    simp only [coeff_poly_zero] at h0
    have hab : a = b := by
      cases a <;> cases b <;> simp_all
    have hvw : poly R v = poly R w := by
      ext n
      have := congrArg (fun q => q.coeff (n + 1)) he
      simpa only [coeff_poly_succ] using this
    rw [hab, poly_injective R v w (by simpa using hl) hvw]

theorem eval_poly (p t : ℕ) (w : List Bool) :
    ((residue p t w : ℕ) : ZMod p) = (poly (ZMod p) w).eval (t : ZMod p) := by
  induction w with
  | nil => simp [residue, poly]
  | cons b w ih =>
    have hr : residue p t (b :: w) = ((if b then 1 else 0) + t * residue p t w) % p := rfl
    rw [hr, ZMod.natCast_mod, poly_cons]
    simp only [eval_add, eval_C, eval_mul, eval_X, Nat.cast_add, Nat.cast_mul, ← ih]
    cases b <;> simp

end Fingerprint

open Fingerprint in
theorem fingerprint_separated {m p : ℕ} (hp : Nat.Prime p) {η : ℝ} (h : (m : ℝ) ≤ η^2 * p) :
    Separated p (@fingerprint m p) η := by
  have : Fact p.Prime := ⟨hp⟩
  intro x y hxy
  set a := List.ofFn x
  set b := List.ofFn y
  have hab : a ≠ b := fun e => hxy (List.ofFn_injective e)
  have hla : a.length = m := List.length_ofFn
  have hlb : b.length = m := List.length_ofFn
  set D : (ZMod p)[X] := poly (ZMod p) a - poly (ZMod p) b
  have hD : D ≠ 0 := by
    intro h0
    exact hab (poly_injective (ZMod p) a b (by rw [hla, hlb]) (sub_eq_zero.mp h0))
  have hdeg : D.natDegree ≤ m := by
    refine (natDegree_sub_le _ _).trans ?_
    have h1 := natDegree_poly (ZMod p) a
    have h2 := natDegree_poly (ZMod p) b
    omega
  have hcard : ((Finset.range p).filter
      (fun t => fingerprint p x t = fingerprint p y t)).card ≤ m := by
    refine le_trans ?_ ((Multiset.toFinset_card_le D.roots).trans ((card_roots' D).trans hdeg))
    refine Finset.card_le_card_of_injOn (fun t : ℕ => (t : ZMod p)) ?_ ?_
    · intro t ht
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at ht
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      rw [mem_roots hD, IsRoot.def]
      have he := congrArg (fun n : ℕ => (n : ZMod p)) ht.2
      simp only [fingerprint, eval_poly] at he
      rw [eval_sub, sub_eq_zero]
      exact he
    · intro s hs t ht hst
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs ht
      have := congrArg ZMod.val hst
      simp only [ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt hs.1, Nat.mod_eq_of_lt ht.1] at this
  calc (((Finset.range p).filter
        (fun t => fingerprint p x t = fingerprint p y t)).card : ℝ)
      ≤ (m : ℝ) := by exact_mod_cast hcard
    _ ≤ η^2 * p := h

end General.Compressed

