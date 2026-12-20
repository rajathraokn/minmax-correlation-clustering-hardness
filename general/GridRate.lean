import GridPower
import LineGeometry

/-! All numerical constraints follow from a single inequality on the
reserve exponent. The geometric weak line theorem remains a premise. -/
namespace General.Compressed.LineTest
open Cslib.Complexity Cslib.Logic.PL
variable {F S : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype S] [Nonempty S]
  {n d D I : ℕ} {φ : CNF ℕ} {ε τ : ℝ}

theorem Nodes.geometric (N : Nodes F S (n+1) d D I φ)
    (no : φ ∉ ThreeSAT) (ht : 0 < τ) (t : τ ≤ 1) (he : 0 < ε) (e : ε ≤ 1)
    (test : Geometric F (n+1) d τ (ε/4))
    (small : ((d+1 : ℕ) : ℝ) ≤ ε*τ^2/12 * Fintype.card F)
    (col : ((d*D : ℕ) : ℝ) ≤ ε*τ^2/12 * Fintype.card S)
    (res : (I : ℝ) ≤ ε*τ^2/12 * Fintype.card F)
    (f : Vec F (n+1) → F) (p : Tape F (n+1) → F → F → F)
    (valid : ∀ v, N.Accept v (p v)) :
    (∑ v, ∑ s, ∑ z, hit (f (N.position v s z)) (p v (N.r s) z)) ≤
      ε * Fintype.card (Tape F (n+1)) * Fintype.card S * Fintype.card F := by
  have dt : (d : ℝ) ≤ ε*τ^2/12 * Fintype.card F := by push_cast at small; linarith
  have sq : τ^2 ≤ τ := by nlinarith
  have lt : ε*τ^2 ≤ τ^2 := mul_le_of_le_one_left (by positivity) e
  refine N.robust no 0 ht (weak_of_geometric (by positivity) test)
    (dt.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg τ]) (by positivity)))
    (small.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    ((div_le_iff₀ (by positivity)).mpr dt) ((div_le_iff₀ (by positivity)).mpr col)
    ((div_le_iff₀ (by positivity)).mpr res) ?_ f p valid
  have one : (1 : ℝ) ≤ ε/4 * Fintype.card F := by
    have le : ε*τ^2/12 ≤ ε/4 := by nlinarith [mul_le_of_le_one_right he.le (sq.trans t)]
    have bound := small.trans (mul_le_mul_of_nonneg_right le (by positivity))
    push_cast at bound
    linarith
  have card : Fintype.card F ≤ Fintype.card (Vec F (n+1)) :=
    Fintype.card_le_of_injective (fun a _ => a) (fun _ _ h => congrFun h 0)
  have one' := one.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) (by positivity))
  simp only [Seeds,Fintype.card_prod,Nat.cast_mul]
  linarith only [mul_le_mul_of_nonneg_right one'
    (show 0 ≤ (Fintype.card (Vec F (n+1)) : ℝ) * Fintype.card F by positivity)]

end General.Compressed.LineTest

namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL
variable {k N : ℕ} {ε τ : ℝ} {φ : CNF ℕ}

theorem scalar_rate (he : 0 < ε)
    (budget : 12 ≤ ε*τ^2*(side N : ℝ)^k) {a b : ℕ}
    (ha : a ≤ (side N)^16) (hb : rows k N ≤ b) :
    (a : ℝ) ≤ ε*τ^2/12 * b := by
  calc (a : ℝ) ≤ (side N : ℝ)^16 := by exact_mod_cast ha
       _ ≤ ε*τ^2/12 * (rows k N : ℝ) := by
        rw [rows,Nat.cast_pow,pow_add]
        linarith only [mul_le_mul_of_nonneg_right budget
          (show 0 ≤ (side N : ℝ)^16 by positivity)]
       _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (by positivity)

/-- If 1/ε ≤ L^b and 1/τ ≤ L^a, one fixed exponent works. -/
theorem reserve (a b : ℕ) (h : 4 ≤ N) (he : 0 < ε)
    (er : 1 ≤ ε * (side N : ℝ)^b) (tr : 1 ≤ τ * (side N : ℝ)^a) :
    12 ≤ ε * τ^2 * (side N : ℝ)^(4 + b + a*2) := by
  have l : (2 : ℝ) ≤ side N := by exact_mod_cast side_large h
  have c : (12 : ℝ) ≤ (side N : ℝ)^4 :=
    le_trans (by norm_num : (12 : ℝ) ≤ 2^4) (pow_le_pow_left₀ (by norm_num) l _)
  have z := mul_le_mul (mul_le_mul c er (by norm_num) (by positivity))
    (pow_le_pow_left₀ (by norm_num) tr 2) (by norm_num) (by positivity)
  rw [pow_add,pow_add,pow_mul]
  linarith only [z]

theorem scalar_robust (h : 4 ≤ N) (size : (encCNF φ).length ≤ N) (no : φ ∉ ThreeSAT)
    (ht : 0 < τ) (t : τ ≤ 1) (he : 0 < ε) (e : ε ≤ 1)
    (budget : 12 ≤ ε*τ^2*(side N : ℝ)^k)
    (test : Geometric (Scalar k N) (dim N+1) (proofDegree (side N) (dim N)) τ (ε/4))
    (f : Vec (Scalar k N) (dim N+1) → Scalar k N)
    (p : Tape (Scalar k N) (dim N+1) → Scalar k N → Scalar k N → Scalar k N)
    (valid : ∀ v, (scalarNodes k φ h size).Accept v (p v)) :
    (∑ v, ∑ s, ∑ z, LineTest.hit (f ((scalarNodes k φ h size).position v s z))
      (p v ((scalarNodes k φ h size).r s) z)) ≤
      ε * Fintype.card (Tape (Scalar k N) (dim N+1)) * rows k N * scalarPrime k N := by
  have hl := side_large h
  have hd := degree_bounds _ _ hl (dim_small N)
  have row : proofDegree (side N) (dim N)+1 ≤ (side N)^16 :=
    hd.1.trans_lt (Nat.pow_lt_pow_right hl (by decide : 10 < 16))
  have col := hd.2.2.1.trans (Nat.pow_le_pow_right (by omega) (by decide : 13 ≤ 16))
  have q : rows k N ≤ Fintype.card (Scalar k N) := by
    rw [ZMod.card]
    have := (scalar_bounds k h).2.1
    omega
  have : Nonempty (Fin (rows k N)) := ⟨⟨0,pow_pos (by omega) _⟩⟩
  have r := (scalarNodes k φ h size).geometric no ht t he e test
    (scalar_rate he budget row q) (scalar_rate he budget col (by simp))
    (scalar_rate he budget hd.2.1 q) f p valid
  simpa only [Fintype.card_fin,ZMod.card] using r

/-- The error required by DecoderData, at the pre-composition input size. -/
theorem scalar_outer (a : ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N) (no : φ ∉ ThreeSAT)
    (test : Geometric (Scalar (5+a*2) N) (dim N+1) (proofDegree (side N) (dim N))
      (1 / (side N : ℝ)^a) ((1 / (side N : ℝ))/4))
    (f : Vec (Scalar (5+a*2) N) (dim N+1) → Scalar (5+a*2) N)
    (p : Tape (Scalar (5+a*2) N) (dim N+1) →
      Scalar (5+a*2) N → Scalar (5+a*2) N → Scalar (5+a*2) N)
    (valid : ∀ v, (scalarNodes (5+a*2) φ h size).Accept v (p v)) :
    (∑ v, ∑ s, ∑ z, LineTest.hit (f ((scalarNodes (5+a*2) φ h size).position v s z))
      (p v ((scalarNodes (5+a*2) φ h size).r s) z)) ≤
      1 / (side N : ℝ) * Fintype.card (Tape (Scalar (5+a*2) N) (dim N+1)) *
        rows (5+a*2) N * scalarPrime (5+a*2) N := by
  have l : (1 : ℝ) ≤ side N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (side_large h))
  have hl : (0 : ℝ) < side N := by linarith
  refine scalar_robust h size no (by positivity) (one_div_le_one_div_of_le
    (by norm_num : (0 : ℝ) < 1) (one_le_pow₀ l) |>.trans (by norm_num))
    (by positivity) (by rw [div_le_iff₀ hl,one_mul]; exact l)
    (reserve a 1 h (by positivity) ?_ ?_) test f p valid
  · rw [pow_one,div_mul_cancel₀ _ hl.ne']
  · rw [div_mul_cancel₀ _ (pow_pos hl a).ne']

end General.Compressed.ClauseField
