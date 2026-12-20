import ScanLayout

namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace Data

theorem flatten {q s : ℕ} (hq : 0 < q) (P : ℕ → ℕ → Prop) :
    (∀ r < (s+1)*q, P (r/q) (r%q)) ↔ ∀ i ≤ s, ∀ x < q, P i x := by
  constructor
  · intro h i hi x hx
    have le : (i+1)*q ≤ (s+1)*q := Nat.mul_le_mul_right q (Nat.succ_le_succ hi)
    rw [Nat.add_mul _ 1,one_mul] at le
    have t := h (x+q*i) (by rw [Nat.mul_comm q]; omega)
    rwa [Nat.add_mul_div_left _ _ hq,Nat.div_eq_of_lt hx,zero_add,
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx] at t
  · exact fun h r hr => h _ (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hq).mpr hr))
      _ (Nat.mod_lt r hq)

variable (u : Data) (h : u.Fits) (bits : Point)
include h

theorem degrees_pass :
    (∀ r < u.phasesN, passes u.q u.seed u.cell u.ops bits (r+1)) ↔
      degrees u.q u.s u.m u.d bits = true := by
  have room := h.room
  let P := fun i x => Residues.interp u.q (u.count i) (u.lineValue bits i) x % u.q =
    u.lineValue bits i x % u.q
  have e : (∀ r < u.phasesN, passes u.q u.seed u.cell u.ops bits (r+1)) ↔
      ∀ i ≤ u.s, ∀ x < u.q, P i x :=
    (forall_congr' fun r => forall_congr' fun hr => u.data_pass h bits r hr).trans
      (flatten (by omega) P)
  have row (i) (hi : i < u.s) :
      u.lineValue bits i = fun z => value u.q (3+u.m+i) z bits := by
    funext z
    simp [lineValue,lineCell,hi.ne]
  have column : u.lineValue bits u.s = fun z => value u.q z 0 bits := by
    funext z
    simp [lineValue,lineCell]
  rw [e]
  simp only [degrees,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Residues.fits,decide_eq_true_eq]
  constructor
  · intro good
    constructor
    · intro i hi
      simpa [P,count,row i hi,hi.ne] using good i hi.le
    · simpa [P,count,column] using good u.s le_rfl
  · rintro ⟨rows,col⟩ i hi
    rcases hi.eq_or_lt with rfl | lt
    · simpa [P,count,column] using col
    · simpa [P,count,row i lt,lt.ne] using rows i lt

theorem residual_pass :
    passes u.q u.seed u.cell u.ops bits 0 ↔
      let Y := fun j => value u.q j 0 bits
      lhs u.q u.seed u.B u.C Y % u.q =
        Residues.total u.q u.m (fun j => Residues.mul u.q (u.D j) (Y (3+j))) % u.q := by
  have room := h.room
  have : NeZero u.q := ⟨by omega⟩
  let Y := fun j => value u.q j 0 bits
  have e : arithmetic u.q bits u.cell u.ops 0 =
      fun j a => residualOp u.q u.m u.B u.C u.D j a (Y j) := by
    funext j a
    simp only [arithmetic,ops,cell,decide_true,ite_true]
    by_cases hj : j < 3+u.m
    · rw [sample_eq bits (by omega : j < u.q) (by omega)]
    · simp [residualOp,show ¬ j ≤ 2 by omega,hj]
  rw [passes,e,ite_eq_left rfl]
  exact residual_run _ _ _ _ _ Y (by omega)

end Data


end General.Compressed.ClauseField.Scan
