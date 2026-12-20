import GridPower
import PackSpec

/-! A view stores all q² field entries, using q bits per cell. Taking
the first marked bit modulo q is total also on malformed words. -/
namespace General.Compressed.ClauseField
open Turing.MultiTapeTM ComputableInPolyTime

def width (q : ℕ) := q*q*q

def pack {q : ℕ} (p : ZMod q → ZMod q → ZMod q) : Cube (width q) :=
  fun i => decide ((p ↑(i.val / q / q) ↑(i.val / q % q)).val = i.val % q)

def block (q t z : ℕ) (w : Point) :=
  (List.range q).map fun i => w.getD (i + q*(z + q*t)) false

def value (q t z : ℕ) (w : Point) := (block q t z w).idxOf true % q

def unpack (q : ℕ) (w : Point) (t z : ZMod q) : ZMod q :=
  ↑(value q t.val z.val w)

variable {q : ℕ} [NeZero q]

theorem block_bit (p : ZMod q → ZMod q → ZMod q) (t z : ZMod q) (i : ℕ) (hi : i < q) :
    (List.ofFn (pack p)).getD (i + q*(z.val + q*t.val)) false =
      decide ((p t z).val = i) := by
  have pos := NeZero.pos q
  have step (a b c : ℕ) (ha : a < q) (hb : b < c) : a + q*b < c*q := by
    have := Nat.mul_le_mul_left q hb
    rw [Nat.mul_succ] at this
    rw [Nat.mul_comm c]
    omega
  have lt : i + q*(z.val + q*t.val) < width q :=
    step _ _ _ hi (step _ _ _ z.val_lt t.val_lt)
  rw [getD_ofFn_lt _ _ lt]
  simp only [pack,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt hi,
    Nat.div_eq_of_lt z.val_lt,zero_add,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt z.val_lt,ZMod.natCast_zmod_val]

theorem unpack_pack (p : ZMod q → ZMod q → ZMod q) : unpack q (List.ofFn (pack p)) = p := by
  funext t z
  let l := block q t.val z.val (List.ofFn (pack p))
  have mem : true ∈ l := List.mem_map.mpr ⟨(p t z).val,List.mem_range.mpr (p t z).val_lt,
    by rw [block_bit p t z _ (p t z).val_lt]; simp⟩
  have low := List.idxOf_lt_length_of_mem mem
  have h : l.idxOf true < q := by simpa [l,block] using low
  have atIdx := List.getElem_idxOf low
  change l[l.idxOf true]'low = true at atIdx
  have eq : (p t z).val = l.idxOf true := by
    apply of_decide_eq_true
    rw [← block_bit p t z _ h]
    simpa only [l,block,List.getElem_map,List.getElem_range] using atIdx
  change ↑(l.idxOf true % q) = p t z
  rw [Nat.mod_eq_of_lt h,← eq,ZMod.natCast_zmod_val]

def symbol (y : ZMod q) := pack (fun _ _ => y)

def recover (q : ℕ) (w : Cube (width q)) := unpack q (List.ofFn w) 0 0

theorem recover_symbol (y : ZMod q) : recover q (symbol y) = y := by
  rw [recover,symbol,unpack_pack]

def output (q y : ℕ) : Point := (List.range (width q)).map fun i => decide (y = i % q)

omit [NeZero q] in
theorem output_symbol (y : ZMod q) : output q y.val = List.ofFn (symbol y) := by
  apply List.ext_getElem
  · simp [output]
  · intro i h1 h2
    simp [output,symbol,pack]

variable {X : Type} {ι : X ↪ List Bool} {u t z y : X → ℕ} {w : X → Point}

theorem width_time (h : ComputableInPolyTime u ι encUnary) :
    ComputableInPolyTime (fun x => width (u x)) ι encUnary :=
  unary_mul' (unary_mul' h h) h

theorem value_time (hu : ComputableInPolyTime u ι encUnary)
    (ht : ComputableInPolyTime t ι encUnary) (hz : ComputableInPolyTime z ι encUnary)
    (hw : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => value (u x) (t x) (z x) (w x)) ι encUnary := by
  have a := unary_mul' hu (unary_add' hz (unary_mul' hu ht))
  have b := fst ι encUnary
  unfold value block
  exact unary_mod' (idxOfWithInput (mapWithInput (unary_range' hu)
    (listGetDWithInput (hw.comp b) (unary_add' (snd ι encUnary) (a.comp b)) false))
    (const true)) hu

theorem output_time (hu : ComputableInPolyTime u ι encUnary)
    (hy : ComputableInPolyTime y ι encUnary) :
    ComputableInPolyTime (fun x => output (u x) (y x)) ι encPoint := by
  unfold output
  exact mapWithInput (unary_range' (width_time hu)) (decide_eq' (hy.comp (fst ι encUnary))
    (unary_mod' (snd ι encUnary) (hu.comp (fst ι encUnary))))

end General.Compressed.ClauseField
