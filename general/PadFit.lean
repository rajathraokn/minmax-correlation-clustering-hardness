import PadMachine
import PadLower
import OuterTest

/-! Sharp conversions for the padded decoder size `M = decoderSize A C a φ = 2^(r^a)`,
where `r = stageRate A C 0 φ`: polylogarithms of `M` are exact powers of `r`,
which gives list and symbol/width bounds, the inverse-log error bound, the
comparison of the list rate with the padded input length, and simultaneous
upper and lower bounds on `M`. Only parameter arithmetic is checked here. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL

/-- The rate is positive (indeed at least 32). -/
theorem stageRate_pos (A C : ℕ) (φ : CNF ℕ) : 0 < stageRate A C 0 φ := by
  have := stageRate_large A C 0 φ
  omega

/-- Exact conversion: the `d`-th power of `log₂ M` is `r^(a*d)`. -/
theorem decoder_polylog (A C a d : ℕ) (φ : CNF ℕ) :
    (Nat.log 2 (decoderSize A C a φ))^d = stageRate A C 0 φ ^ (a*d) := by
  rw [decoderSize_log, ← pow_mul]

/-- Monotone form: any polylog of `M` with `a*d ≤ e` is at most `r^e`. -/
theorem decoder_polylog_le {A C a d e : ℕ} (h : a*d ≤ e) (φ : CNF ℕ) :
    (Nat.log 2 (decoderSize A C a φ))^d ≤ stageRate A C 0 φ ^ e := by
  rw [decoder_polylog]
  exact Nat.pow_le_pow_right (stageRate_pos A C φ) h

/-- For `a ≥ 2`, `log₂ M = r^a` is at least `4r`. -/
theorem four_rate_le_decoder_log {A C a : ℕ} (ha : 2 ≤ a) (φ : CNF ℕ) :
    4 * stageRate A C 0 φ ≤ Nat.log 2 (decoderSize A C a φ) := by
  rw [decoderSize_log]
  have r32 := stageRate_large A C 0 φ
  have sq : stageRate A C 0 φ ^ 2 ≤ stageRate A C 0 φ ^ a :=
    Nat.pow_le_pow_right (by omega) ha
  rw [pow_two] at sq
  nlinarith

/-- Error conversion: for `a ≥ 2`, the inverse log of `M` is at most `1/(4r)`. -/
theorem decoder_error {A C a : ℕ} (ha : 2 ≤ a) (φ : CNF ℕ) :
    1 / (Nat.log 2 (decoderSize A C a φ) : ℝ) ≤ 1 / (4 * (stageRate A C 0 φ : ℝ)) := by
  have h := four_rate_le_decoder_log (A := A) (C := C) ha φ
  have hr : (0 : ℝ) < 4 * (stageRate A C 0 φ : ℝ) := by
    have := stageRate_pos A C φ
    positivity
  apply one_div_le_one_div_of_le hr
  exact_mod_cast h

/-- The outer list rate `r^(D+2)` fits twice into `log₂ N` for the padded input
size `N`, provided `D+3 ≤ C+1` and the denominator is at least `2*16^(D+2)`. -/
theorem outer_rate_bound {A C D : ℕ} (h : D + 3 ≤ C+1) (φ : CNF ℕ)
    (hg : 2 * 16^(D+2) ≤ denominator A C φ) :
    2 * listRate A C D φ ≤ Nat.log 2 (paddedSize A C φ) := by
  let N := paddedSize A C φ
  let g := denominator A C φ
  have lo : 2 ≤ g := (source_scale_large (paddedSize_large A C φ)).1
  have fit : g^(C+1) ≤ scale N := (sourceG_spec C (scale N)).2.1
  have small : scale N ≤ Nat.log 2 N :=
    (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  calc 2 * listRate A C D φ = (2 * 16^(D+2)) * g^(D+2) := by
        rw [listRate, stageRate_zero, mul_pow, Nat.mul_assoc]
    _ ≤ g * g^(D+2) := Nat.mul_le_mul_right _ hg
    _ = g^(D+3) := by rw [pow_succ g (D+2), Nat.mul_comm]
    _ ≤ g^(C+1) := Nat.pow_le_pow_right (by omega) h
    _ ≤ scale N := fit
    _ ≤ Nat.log 2 N := small

/-- Simultaneous lower and upper size guarantees for the decoder padding: for
each `C` and `K` there is a rate threshold `T` such that for every `A`, every
`1 ≤ a ≤ C+1` and every formula whose rate is at least `T`,
`(log₂ N)^K ≤ M ≤ N^(16^a)`. -/
theorem decoderSize_bounds (C K : ℕ) :
    ∃ T : ℕ, ∀ (A a : ℕ) (φ : CNF ℕ), 1 ≤ a → a ≤ C+1 → T ≤ stageRate A C 0 φ →
      (Nat.log 2 (paddedSize A C φ))^K ≤ decoderSize A C a φ ∧
        decoderSize A C a φ ≤ (paddedSize A C φ)^(16^a) := by
  obtain ⟨T, hT⟩ := pad_covers C K
  exact ⟨T, fun A a φ h1 h2 hr => ⟨hT A a φ h1 hr, decoderSize_le h2 φ⟩⟩

/-- Threshold-free form: for all sufficiently large `A`, every `1 ≤ a ≤ C+1`
and every formula satisfy `(log₂ N)^K ≤ M ≤ N^(16^a)`. -/
theorem decoderSize_bounds_large_A (C K : ℕ) :
    ∃ A₀ : ℕ, ∀ A : ℕ, A₀ ≤ A → ∀ (a : ℕ) (φ : CNF ℕ), 1 ≤ a → a ≤ C+1 →
      (Nat.log 2 (paddedSize A C φ))^K ≤ decoderSize A C a φ ∧
        decoderSize A C a φ ≤ (paddedSize A C φ)^(16^a) := by
  obtain ⟨A₀, hA⟩ := pad_covers_large_A C K
  exact ⟨A₀, fun A hA' a φ h1 h2 => ⟨hA A hA' a φ h1, decoderSize_le h2 φ⟩⟩

end General.Compressed

