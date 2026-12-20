import ScanSpec

namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable (k A C : ℕ)

def config (z : TapeKey) : Data :=
  let q := modulus k A C z.1
  let N := paddedSize A C z.1
  let g := atGrid k A C z.1 z.2
  ⟨q, slices k A C z.1, dim N, proofDegree (side N) (dim N), g (flag z.1),
    fun j => g (slope z.1 j), fun j => g (offsetValue q z.1 j),
    fun i => Residues.product q (side N) fun j =>
      Residues.sub q (pointArg q (dim N) z.2 i) j⟩

def ready (z : TapeKey) :=
  if decide (tapesN (modulus k A C z.1) (radius A C z.1) ≤ z.2) then false else widthOK z.1

theorem fits (z : TapeKey) : (config k A C z).Fits := by
  let N := paddedSize A C z.1
  have h : 4 ≤ N := padded_four A C z.1
  have hl := side_large h
  have hd := degree_bounds _ _ hl (dim_small N)
  have room := (scalar_bounds k h).2.1
  have le : (side N)^16 ≤ rows k N := Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ 16+k)
  have big : (side N)^16 < scalarPrime k N := by omega
  exact ⟨room,
    hd.1.trans_lt ((Nat.pow_le_pow_right (by omega) (by decide : 10 ≤ 16)).trans_lt big),
    hd.2.2.1.trans_lt ((Nat.pow_le_pow_right (by omega) (by decide : 13 ≤ 16)).trans_lt big)⟩

theorem config_spec (z : TapeKey) (bits : Point) :
    let u := config k A C z
    stream u.cell u.ops bits (initial u.q u.seed (ready k A C z)) u.q u.length = 0 ↔
      (outerTable k A C z.1).check z.2 bits = true := by
  let u := config k A C z
  have h := fits k A C z
  have hq : 0 < u.q := (primeFact k (paddedSize A C z.1)).out.pos
  have res : passes u.q u.seed u.cell u.ops bits 0 ↔ verify k A C z.1 z.2 bits = true := by
    rw [u.residual_pass h,verify]
    simp only [decide_eq_true_eq]
    rfl
  change stream u.cell u.ops bits (initial u.q u.seed (ready k A C z)) u.q u.length = 0 ↔ _
  rw [Data.length,phases _ _ _ hq,res,u.degrees_pass h,check_split,residual_eq]
  unfold ready checks
  split <;> simp only [Bool.and_eq_true,Bool.false_eq_true,false_and,and_false]
  · exact ⟨fun ⟨w,r,d⟩ => ⟨⟨w,d⟩,r⟩,fun ⟨⟨w,d⟩,r⟩ => ⟨w,r,d⟩⟩


end General.Compressed.ClauseField.Scan
