import SourcePadding

/-! A fixed number of cube-root steps suffices to get from any
prescribed inverse polylogarithm to the padded target. This checks only
the rate and error arithmetic, not existence of the requisite PCPs. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private theorem log_square (u : ℕ) : (u+1)^2 ≤ 4 * 2^u := by
  induction u with
  | zero => decide
  | succ u ih =>
    by_cases h : u = 0
    · subst u; decide
    rw [pow_succ 2, ← Nat.mul_assoc]
    by_cases hu : u = 1
    · subst u; decide
    have big : 2 ≤ u := by omega
    nlinarith

theorem log_scale_bound (N : ℕ) : Nat.log 2 N ≤ 4 * (scale N + 1)^4 := by
  let L := Nat.log 2 N
  let b := scale N + 1
  let d := Nat.log 2 L + 1
  have fit : L ≤ b^2 * d := by
    exact (Nat.le_succ L).trans ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp
      (Nat.lt_succ_sqrt' (L / d)))
  by_cases h : L = 0
  · exact h.le.trans (Nat.zero_le _)
  have sq : d^2 ≤ 4 * L := (log_square _).trans (Nat.mul_le_mul_left _
    (Nat.pow_log_le_self _ h))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero h)
  calc L * L = L^2 := (pow_two _).symm
       _ ≤ (b^2 * d)^2 := Nat.pow_le_pow_left fit _
       _ ≤ (b^2)^2 * (4 * L) := by rw [mul_pow]; exact Nat.mul_le_mul_left _ sq
       _ = 4 * b^4 * L := by ring

def stageRate (A C i : ℕ) (φ : CNF ℕ) := (16 * denominator A C φ)^(3^i)

theorem stageRate_poly (A C i : ℕ) :
    ComputableInPolyTime (stageRate A C i) encCNF encUnary :=
  (unary_pow (3^i)).comp (unary_mul' (const 16) (denominator_poly A C))

theorem stageRate_succ (A C i : ℕ) (φ : CNF ℕ) :
    stageRate A C (i+1) φ = (stageRate A C i φ)^3 := by
  rw [stageRate,stageRate,pow_succ 3,pow_mul]

theorem stageRate_large (A C i : ℕ) (φ : CNF ℕ) : 32 ≤ stageRate A C i φ := by
  have h : 2 ≤ denominator A C φ := (source_scale_large (paddedSize_large A C φ)).1
  exact le_trans (by omega : 32 ≤ 16 * denominator A C φ)
    (Nat.le_self_pow (by positivity : 3^i ≠ 0) _)

theorem fixed_depth (A C K : ℕ) :
    ∃ i : ℕ, ∀ φ : CNF ℕ, (Nat.log 2 (paddedSize A C φ))^K ≤ stageRate A C i φ := by
  let i := (4*(C+1)+1)*K
  refine ⟨i, fun φ => ?_⟩
  let g := denominator A C φ
  have lo : 2 ≤ g := (source_scale_large (paddedSize_large A C φ)).1
  have hi : scale (paddedSize A C φ) + 1 ≤ (16*g)^(C+1) :=
    (sourceG_spec C _).2.2.trans_le (Nat.pow_le_pow_left (by change g+1 ≤ 16*g; omega) _)
  have step : Nat.log 2 (paddedSize A C φ) ≤ (16*g)^(4*(C+1)+1) := by
    refine (log_scale_bound _).trans ?_
    rw [pow_succ (16*g), Nat.mul_comm 4 (C+1),pow_mul,Nat.mul_comm 4]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hi _) (by omega)
  refine (Nat.pow_le_pow_left step K).trans ?_
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by omega : 0 < 16*g)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 3) i))

theorem stage_error {r δ L Δ η α : ℝ} (large : 32 ≤ r)
    (inner : δ ≤ 1/(4*r)) (list : L ≤ 8*r) (nonneg : 0 ≤ L)
    (outer : Δ ≤ 1/r^3) (rotation : η ≤ 1/r^3) (alphabet : α ≤ 1/(4*r)) :
    δ + L*(Δ+η) + α ≤ 1/r := by
  have hr : 0 < r := by linarith
  have h := (mul_le_mul_of_nonneg_left (add_le_add outer rotation) nonneg).trans
    (mul_le_mul_of_nonneg_right list (by positivity))
  refine (add_le_add (add_le_add inner h) alphabet).trans ?_
  field_simp
  nlinarith

end General.Compressed
