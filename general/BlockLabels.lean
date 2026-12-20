import BlockInput

/-! Only an honest table must round-trip. Unequal encodings of the
same field element need not agree at a projection edge. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {q n : ℕ} [NeZero q]

def store (n : ℕ) (p : ZMod q → ZMod q → ZMod q) :=
  NandCode.extendBits n (pack p)

def label (n : ℕ) (y : ZMod q) := NandCode.extendBits n (symbol y)
def unlabel (q : ℕ) (x : Cube n) := unpack q (List.ofFn x) 0 0

omit [NeZero q] in
theorem store_short (n : ℕ) (p : ZMod q → ZMod q → ZMod q) :
    Short (width q) (store n p) := by
  intro i hi
  simp [store,NandCode.extendBits,shortSlice,not_lt.mpr hi]

theorem store_eq (fit : width q ≤ n) (p : ZMod q → ZMod q → ZMod q) :
    unpack q (List.ofFn (store n p)) = p := by
  have b (t z : ZMod q) : block q t.val z.val (List.ofFn (store n p)) =
      block q t.val z.val (List.ofFn (pack p)) := by
    refine List.map_congr_left fun i hi => ?_
    have step (a b c : ℕ) (ha : a < q) (hb : b < c) : a + q*b < c*q := by
      have := Nat.mul_le_mul_left q hb
      rw [Nat.mul_succ] at this
      rw [Nat.mul_comm c]
      omega
    have lt : i + q*(z.val + q*t.val) < width q :=
      step _ _ _ (List.mem_range.mp hi) (step _ _ _ z.val_lt t.val_lt)
    rw [getD_ofFn_lt _ _ (lt.trans_le fit)]
    simp only [store,NandCode.extendBits,shortSlice,lt,ite_true,zero_add]
  have e : unpack q (List.ofFn (store n p)) = unpack q (List.ofFn (pack p)) := by
    funext t z
    rw [unpack,unpack,value,value,b]
  exact e.trans (unpack_pack p)

theorem label_eq (fit : width q ≤ n) (y : ZMod q) :
    unlabel q (label n y) = y := by
  change unpack q (List.ofFn (store n (fun _ _ => y))) 0 0 = y
  rw [store_eq fit]

theorem value_val (t z : ZMod q) (xs : Point) :
    (unpack q xs t z).val = value q t.val z.val xs :=
  ZMod.val_natCast_of_lt (Nat.mod_lt _ (NeZero.pos q))

theorem slot_parts {s : ℕ} (a : Fin s) (z : ZMod q) :
    (slotIndex q s (a,z)).val / q = a.val ∧ (slotIndex q s (a,z)).val % q = z.val := by
  rw [slot_val,Nat.add_mul_div_left _ _ (NeZero.pos q),Nat.div_eq_of_lt z.val_lt,
    zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.val_lt]
  exact ⟨rfl,rfl⟩

namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)

theorem read_eq (n : ℕ) (a : Fin U.s) (z : ZMod U.q) (xs : Point) :
    U.read n (slotIndex _ _ (a,z)).val xs =
      label n (unpack U.q xs (h.rows a) z) := by
  obtain ⟨d,r⟩ := slot_parts a z
  simp only [read,d,r,← h.row_val,← value_val,output_symbol]
  rfl

end Valid
end General.Compressed.ClauseField.BlockInput
