import GridEval
import ScalarCheck

/-! Natural-number inputs to the extension machine. Variable labels
are compared in binary. Only ranks, indices and residues use unary. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def pointArg (q m i j : ℕ) :=
  Residues.digit q (m+1) (i / (q^(m+1)*q^(m+1))) (j+1)

theorem pointArg_eq {q m : ℕ} [NeZero q] (i : Fin (tapesN q (m+1))) (j : Fin m) :
    (pointArg q m i.val j.val : ZMod q) =
      tailPoint ((tapeIndex q (m+1)).symm i).1 j := by
  let a := ((tapeIndex q (m+1)).symm i).1
  have he : a = (digits q (m+1)).symm (finProdFinEquiv.symm i).1 := rfl
  change _ = a j.succ
  rw [← ZMod.natCast_zmod_val (a j.succ),he,digit_at,pointArg,Residues.digit,
    min_eq_right (by omega : j.val+1 ≤ m+1)]
  rfl

theorem grid_cap (A C : ℕ) :
    ComputableInPolyTime (fun φ => side (paddedSize A C φ) ^ dim (paddedSize A C φ))
      encCNF encUnary := by
  have b : PolyBounded (fun φ => (encCNF φ).length) (paddedSize A C) := by
    simpa using (paddedSize_poly A C).polyBounded_length
  have p (φ : CNF ℕ) : 0 < side (paddedSize A C φ) :=
    lt_of_lt_of_le (by decide : 0 < 2) (side_large (padded_four A C φ))
  exact power_time (side_time A C) (dim_time A C) p ((b.pow 6).mono fun φ =>
    (Nat.pow_le_pow_right (p φ) (Nat.le_succ _)).trans (side_power (padded_four A C φ)))

def atGrid (k A C : ℕ) (φ : CNF ℕ) (i : ℕ) (f : ℕ → ℕ) :=
  let N := paddedSize A C φ
  Residues.grid (modulus k A C φ) (side N) (dim N) f
    (pointArg (modulus k A C φ) (dim N) i)

variable {X : Type} {ι : X ↪ List Bool} {src : X → CNF ℕ} {a j r : X → ℕ}
    {f : X → ℕ → ℕ}

theorem point_time (k A C : ℕ) (hφ : ComputableInPolyTime src ι encCNF)
    (hi : ComputableInPolyTime a ι encUnary) (hj : ComputableInPolyTime j ι encUnary) :
    ComputableInPolyTime (fun z => pointArg (modulus k A C (src z))
      (dim (paddedSize A C (src z))) (a z) (j z)) ι encUnary := by
  have space := (space_time k A C).comp hφ
  exact Residues.digit_time ((scalarPrime_time k A C).comp hφ)
    (fun z => (primeFact k (paddedSize A C (src z))).out.pos)
    (unary_add' ((dim_time A C).comp hφ) (const 1)) space
    (unary_div' hi (unary_mul' space space)) (unary_add' hj (const 1))

theorem atGrid_time (k A C : ℕ) (hφ : ComputableInPolyTime src ι encCNF)
    (hi : ComputableInPolyTime a ι encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun z => atGrid k A C (src z) (a z) (f z)) ι encUnary := by
  have p := fst ι encUnary
  exact Residues.grid_time ((scalarPrime_time k A C).comp hφ)
    (fun z => (primeFact k (paddedSize A C (src z))).out.pos) ((side_time A C).comp hφ)
    (fun z => lt_of_lt_of_le (by decide : 0 < 2) (side_large (padded_four A C (src z))))
    ((dim_time A C).comp hφ) ((grid_cap A C).comp hφ) hf
    (point_time k A C (hφ.comp p) (hi.comp p) (snd _ _))

def flag (φ : CNF ℕ) (r : ℕ) := if decide (φ.length ≤ r) then 0 else 1
def markedSlot (φ : CNF ℕ) (j r : ℕ) := decide ((φ.getD r []).length ≤ j)
def lit (φ : CNF ℕ) (j r : ℕ) := (φ.getD r []).getD j (0,false)
def slope (φ : CNF ℕ) (j r : ℕ) := if markedSlot φ j r then 0 else 1
def offsetValue (q : ℕ) (φ : CNF ℕ) (j r : ℕ) :=
  if markedSlot φ j r then 1 else if (lit φ j r).2 then Residues.sub q 0 1 else 0

abbrev litEnc := encProd encNat encBool

theorem flag_time (hφ : ComputableInPolyTime src ι encCNF) (hr : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun z => flag (src z) (r z)) ι encUnary :=
  ComputableInPolyTime.ite (unary_le' (length_list' hφ) hr) (const 0) (const 1)

theorem markedSlot_time (hφ : ComputableInPolyTime src ι encCNF)
    (hj : ComputableInPolyTime j ι encUnary) (hr : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun z => markedSlot (src z) (j z) (r z)) ι encBool :=
  unary_le' (length_list' (listGetDWithInput hφ hr [])) hj

theorem lit_time (hφ : ComputableInPolyTime src ι encCNF) (hj : ComputableInPolyTime j ι encUnary)
    (hr : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun z => lit (src z) (j z) (r z)) ι litEnc :=
  listGetDWithInput (listGetDWithInput hφ hr []) hj (0,false)

theorem slope_time (hφ : ComputableInPolyTime src ι encCNF)
    (hj : ComputableInPolyTime j ι encUnary) (hr : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun z => slope (src z) (j z) (r z)) ι encUnary :=
  ComputableInPolyTime.ite (markedSlot_time hφ hj hr) (const 0) (const 1)

theorem offsetValue_time (hq : ComputableInPolyTime a ι encUnary)
    (hφ : ComputableInPolyTime src ι encCNF)
    (hj : ComputableInPolyTime j ι encUnary) (hr : ComputableInPolyTime r ι encUnary) :
    ComputableInPolyTime (fun z => offsetValue (a z) (src z) (j z) (r z)) ι encUnary :=
  ComputableInPolyTime.ite (markedSlot_time hφ hj hr) (const 1)
    (ComputableInPolyTime.ite (lit_time hφ hj hr).snd'
      (Residues.sub_time hq (const 0) (const 1)) (const 0))

theorem vars_time : ComputableInPolyTime (fun φ : CNF ℕ => φ.vars) encCNF (encList encNat) := by
  unfold CNF.vars
  exact mapWithInput (ComputableInPolyTime.flatten litEnc) (snd encCNF litEnc).fst'

def addrValue (b m cap : ℕ) (φ : CNF ℕ) (j r i : ℕ) :=
  let v := φ.vars.idxOf (lit φ j r).1
  if decide (cap ≤ v) then 0 else Residues.digit b m v i

theorem addrValue_time (A C : ℕ) (hφ : ComputableInPolyTime src ι encCNF)
    (hj : ComputableInPolyTime j ι encUnary) (hr : ComputableInPolyTime r ι encUnary)
    (hi : ComputableInPolyTime a ι encUnary) :
    ComputableInPolyTime (fun z => addrValue (side (paddedSize A C (src z)))
      (dim (paddedSize A C (src z))) (side (paddedSize A C (src z)) ^ dim (paddedSize A C (src z)))
      (src z) (j z) (r z) (a z)) ι encUnary := by
  have cap := (grid_cap A C).comp hφ
  have v := idxOfWithInput (vars_time.comp hφ) (lit_time hφ hj hr).fst'
  exact ComputableInPolyTime.ite (unary_le' cap v) (const 0)
    (Residues.digit_time ((side_time A C).comp hφ)
      (fun z => lt_of_lt_of_le (by decide : 0 < 2) (side_large (padded_four A C (src z))))
      ((dim_time A C).comp hφ) cap v hi)

variable {b m q : ℕ} [Fact q.Prime]

def cell (a : Address b m) := (finFunctionFinEquiv a).val

theorem flag_eq (φ : CNF ℕ) (a : Address b m) :
    (flag φ (cell a) : ZMod q) = if (entry φ a).isSome then 1 else 0 := by
  simp [flag,cell,entry]
  split <;> simp_all

theorem lit_eq (φ : CNF ℕ) (j : Fin 3) (a : Address b m) :
    lit φ j.val (cell a) = (slot φ j a).getD (0,false) := by
  unfold lit slot entry cell
  simp only [List.getD_eq_getElem?_getD]
  cases φ[(finFunctionFinEquiv a).val]? <;> simp

theorem absent (φ : CNF ℕ) (j : Fin 3) (a : Address b m) :
    markedSlot φ j.val (cell a) = true ↔ slot φ j a = none := by
  unfold markedSlot slot entry cell
  simp only [List.getD_eq_getElem?_getD]
  cases φ[(finFunctionFinEquiv a).val]? <;> simp

theorem slope_eq (φ : CNF ℕ) (j : Fin 3) (a : Address b m) :
    (slope φ j.val (cell a) : ZMod q) = coeff (slot φ j a) := by
  rw [slope,if_congr (absent φ j a) rfl rfl]
  cases slot φ j a <;> simp [coeff]

theorem offset_eq (φ : CNF ℕ) (j : Fin 3) (a : Address b m) :
    (offsetValue q φ j.val (cell a) : ZMod q) = bias (slot φ j a) := by
  rw [offsetValue,if_congr (absent φ j a) rfl rfl,lit_eq]
  cases slot φ j a with
  | none => simp [bias]
  | some l => cases l with | mk x b => cases b <;> simp [bias,Residues.cast_sub]

theorem addr_eq {φ : CNF ℕ} (L : Layout φ b m) (j : Fin 3) (a : Address b m) (i : Fin m) :
    addrValue b m (b^m) φ j.val (cell a) i.val =
      (L.addr ((slot φ j a).getD (0,false)).1 i).val := by
  simp only [addrValue,lit_eq,Layout.addr]
  split
  next h => rw [dite_eq_right (not_lt.mpr (of_decide_eq_true h))]
  next h =>
    simp only [decide_eq_true_eq,not_le] at h
    rw [dite_eq_left h]
    have e := Residues.digit_eq (finFunctionFinEquiv.symm
      ⟨_,h⟩ : Address b m) i
    rwa [Equiv.apply_symm_apply] at e

end General.Compressed.ClauseField
