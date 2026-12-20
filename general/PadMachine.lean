import FixedDepth

/-! The padding machine for Dinur-Meir composition on encoded CNF: a word
of 2^(r^a) positions, where r is the first-stage rate. Since the rate is
a fixed multiple of the source denominator g and g^(C+1) is at most the
scale, the padded length is polynomial in the input length. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def decoderSize (A C a : ℕ) (φ : CNF ℕ) := 2 ^ ((stageRate A C 0 φ)^a)

theorem decoderSize_log (A C a : ℕ) (φ : CNF ℕ) :
    Nat.log 2 (decoderSize A C a φ) = (stageRate A C 0 φ)^a :=
  Nat.log_pow (by decide) _

theorem stageRate_zero (A C : ℕ) (φ : CNF ℕ) :
    stageRate A C 0 φ = 16 * denominator A C φ := by
  rw [stageRate, pow_zero, pow_one]

theorem decoderSize_le {A C a : ℕ} (ha : a ≤ C+1) (φ : CNF ℕ) :
    decoderSize A C a φ ≤ (paddedSize A C φ)^(16^a) := by
  let N := paddedSize A C φ
  let g := denominator A C φ
  have lo : 2 ≤ g := (source_scale_large (paddedSize_large A C φ)).1
  have fit : g^(C+1) ≤ scale N := (sourceG_spec C (scale N)).2.1
  have small : scale N ≤ Nat.log 2 N := (Nat.sqrt_le_self _).trans (Nat.div_le_self _ _)
  have ga : g^a ≤ Nat.log 2 N :=
    ((Nat.pow_le_pow_right (by omega) ha).trans fit).trans small
  have hN : N ≠ 0 := by
    intro h
    have p : 0 < g^a := Nat.pow_pos (by omega)
    rw [h, Nat.log_zero_right] at ga
    omega
  have base : 2^(g^a) ≤ N := (Nat.pow_le_pow_right (by decide) ga).trans
    (Nat.pow_log_le_self 2 hN)
  calc decoderSize A C a φ = (2^(g^a))^(16^a) := by
        rw [decoderSize, stageRate_zero, ← pow_mul, mul_pow, Nat.mul_comm]
    _ ≤ N^(16^a) := Nat.pow_le_pow_left base _

theorem decoderSize_poly {A C a : ℕ} (ha : a ≤ C+1) :
    ComputableInPolyTime (decoderSize A C a) encCNF encUnary := by
  have hn : PolyBounded (fun φ => (encCNF φ).length) (paddedSize A C) := by
    simpa using (paddedSize_poly A C).polyBounded_length
  have count := (unary_pow a).comp (stageRate_poly A C 0)
  have h := tuples_poly (enc := encBool) (A := fun _ : CNF ℕ => [false,true])
    (r := fun φ => (stageRate A C 0 φ)^a) (const _) count
    ((hn.pow (16^a)).mono fun φ => by
      simpa [decoderSize] using decoderSize_le ha φ)
  have eq : decoderSize A C a = fun φ => (tuples [false,true] ((stageRate A C 0 φ)^a)).length := by
    funext φ
    rw [tuples_length]
    rfl
  rw [eq]
  exact length_list' h

end General.Compressed

