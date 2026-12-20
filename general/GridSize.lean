import GridTable
import SourcePadding

/-! Two unary binary logarithms suffice to choose the grid. The grid
contains a position for every clause and every literal occurrence in
the original encoded input, even if a clause exceeds width three. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def side (N : ℕ) := Nat.log 2 N

def dim (N : ℕ) := side N / Nat.log 2 (side N) + 1

variable {N : ℕ}

theorem side_large (h : 4 ≤ N) : 2 ≤ side N :=
  Nat.le_log_of_pow_le (by decide) (show 2^2 ≤ N from h)

theorem log_side_pos (h : 4 ≤ N) : 0 < Nat.log 2 (side N) :=
  Nat.le_log_of_pow_le (by decide) (by simpa using side_large h)

theorem dim_small (N : ℕ) : dim N ≤ side N + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)

theorem capacity (h : 4 ≤ N) : N ≤ (side N)^(dim N) := by
  let k := Nat.log 2 (side N)
  have fits : side N < k * dim N := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (log_side_pos h)).mp (Nat.lt_succ_self _)
  have p := side_large h
  calc N ≤ 2^(side N+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
       _ ≤ 2^(k*dim N) := Nat.pow_le_pow_right (by decide) fits
       _ = (2^k)^dim N := pow_mul _ _ _
       _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

theorem side_power (h : 4 ≤ N) : (side N)^(dim N+1) ≤ N^6 := by
  let k := Nat.log 2 (side N)
  have p := side_large h
  have hk : 1 ≤ k := log_side_pos h
  have hl : k ≤ side N := (Nat.log_lt_self 2 (by omega)).le
  have exp : (k+1)*(dim N+1) ≤ side N*6 := by
    have e : k * dim N ≤ side N + k := by
      unfold dim
      rw [Nat.mul_add,Nat.mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le (side N) k) _
    have := dim_small N
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  calc _ ≤ (2^(k+1))^(dim N+1) :=
          Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (side N)).le _
       _ = 2^((k+1)*(dim N+1)) := (pow_mul _ _ _).symm
       _ ≤ 2^(side N*6) := Nat.pow_le_pow_right (by decide) exp
       _ = (2^side N)^6 := pow_mul _ _ _
       _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

theorem point_count (h : 4 ≤ N) {q a : ℕ} (hq : q ≤ (side N)^a) :
    q^(dim N+1) ≤ N^(6*a) := by
  calc _ ≤ ((side N)^a)^(dim N+1) := Nat.pow_le_pow_left hq _
       _ = ((side N)^(dim N+1))^a := by rw [← pow_mul,← pow_mul,Nat.mul_comm a]
       _ ≤ (N^6)^a := Nat.pow_le_pow_left (side_power h) _
       _ = _ := (pow_mul _ _ _).symm

theorem input_counts (φ : CNF ℕ) :
    φ.length ≤ (encCNF φ).length ∧ φ.vars.length ≤ (encCNF φ).length := by
  refine ⟨Cslib.Encoding.length_le_length_encList _ φ,?_⟩
  let e := encProd encNat encBool
  rw [CNF.length_vars]
  refine le_trans ?_ (sum_length_le_length_encList (encList e) φ)
  induction φ with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (Cslib.Encoding.length_le_length_encList e c) ih

theorem layout (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N) :
    Layout φ (side N) (dim N) :=
  ⟨lt_of_lt_of_le (by decide : 0 < 2) (side_large h),
    (input_counts φ).1.trans (size.trans (capacity h)),
    (input_counts φ).2.trans (size.trans (capacity h))⟩

theorem side_time (A C : ℕ) :
    ComputableInPolyTime (fun φ => side (paddedSize A C φ)) encCNF encUnary :=
  unary_log_two.comp (paddedSize_poly A C)

theorem dim_time (A C : ℕ) :
    ComputableInPolyTime (fun φ => dim (paddedSize A C φ)) encCNF encUnary :=
  unary_add' (unary_div' (side_time A C) (unary_log_two.comp (side_time A C))) (const 1)

end General.Compressed.ClauseField
