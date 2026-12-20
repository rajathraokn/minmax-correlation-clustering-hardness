import GridPower
import PowerRun

/-! Number a point by its base-q digits. Use the same point order on
each factor of a tape and reserve the last digit of a slot for z. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {q n s : ℕ} [NeZero q]

def digits (q n : ℕ) [NeZero q] : Vec (ZMod q) n ≃ Fin (q^n) :=
  (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv q).toEquiv.symm).trans finFunctionFinEquiv

def tapesN (q n : ℕ) := q^n * (q^n * q^n)

def tapeIndex (q n : ℕ) [NeZero q] : Tape (ZMod q) n ≃ Fin (tapesN q n) :=
  ((digits q n).prodCongr (((digits q n).prodCongr (digits q n)).trans
    finProdFinEquiv)).trans finProdFinEquiv

def slotIndex (q s : ℕ) [NeZero q] : Fin s × ZMod q ≃ Fin (s*q) :=
  ((Equiv.refl _).prodCongr (ZMod.finEquiv q).toEquiv.symm).trans finProdFinEquiv

theorem val_fin (x : Fin q) : (ZMod.finEquiv q x).val = x.val := by
  cases q with
  | zero => exact Fin.elim0 x
  | succ => rfl

theorem fin_val (x : ZMod q) : ((ZMod.finEquiv q).symm x).val = x.val :=
  (val_fin ((ZMod.finEquiv q).symm x)).symm.trans (by rw [RingEquiv.apply_symm_apply])

theorem digit_at (x : Fin (q^n)) (i : Fin n) :
    ((digits q n).symm x i).val = (x.val / q^i.val) % q := by
  exact val_fin (finFunctionFinEquiv.symm x i)

theorem index_val (x : Vec (ZMod q) n) :
    (digits q n x).val = ∑ i, (x i).val * q^i.val := by
  change (∑ i, ((ZMod.finEquiv q).symm (x i)).val * q^i.val) = _
  simp_rw [fin_val]

theorem slot_val (x : Fin s) (z : ZMod q) :
    (slotIndex q s (x,z)).val = z.val + q*x.val := by
  change ((ZMod.finEquiv q).symm z).val + q*x.val = _
  rw [fin_val]

theorem power_time {X : Type} {ι : X ↪ List Bool} {u r : X → ℕ}
    (base : ComputableInPolyTime u ι encUnary) (exp : ComputableInPolyTime r ι encUnary)
    (pos : ∀ x, 0 < u x)
    (bound : PolyBounded (fun x => (ι x).length) (fun x => u x ^ r x)) :
    ComputableInPolyTime (fun x => u x ^ r x) ι encUnary := by
  have b := tuples_poly (unary_range' base) exp (bound.mono (by
    intro x
    simp [max_eq_right (show 1 ≤ u x from pos x)]))
  simpa only [tuples_length,List.length_range] using length_list' b

def radius (A C : ℕ) (φ : CNF ℕ) := dim (paddedSize A C φ) + 1
def modulus (k A C : ℕ) (φ : CNF ℕ) := scalarPrime k (paddedSize A C φ)
def slices (k A C : ℕ) (φ : CNF ℕ) := rows k (paddedSize A C φ)

theorem padded_four (A C : ℕ) (φ : CNF ℕ) : 4 ≤ paddedSize A C φ :=
  (cutoffN_four A C).trans (paddedSize_large A C φ)

theorem space_time (k A C : ℕ) :
    ComputableInPolyTime (fun φ => modulus k A C φ ^ radius A C φ) encCNF encUnary := by
  have b : PolyBounded (fun φ => (encCNF φ).length) (paddedSize A C) := by
    simpa using (paddedSize_poly A C).polyBounded_length
  exact power_time (scalarPrime_time k A C) (unary_add' (dim_time A C) (const 1))
    (fun φ => (primeFact k (paddedSize A C φ)).out.pos)
    ((b.pow (6*(19+k))).mono fun φ => point_count (padded_four A C φ)
      (scalar_bounds k (padded_four A C φ)).2.2)

theorem tapes_time (k A C : ℕ) :
    ComputableInPolyTime (fun φ => tapesN (modulus k A C φ) (radius A C φ)) encCNF encUnary :=
  let p := space_time k A C
  unary_mul' p (unary_mul' p p)

theorem slots_time (k A C : ℕ) :
    ComputableInPolyTime (fun φ => slices k A C φ * modulus k A C φ) encCNF encUnary :=
  unary_mul' (rows_time k A C) (scalarPrime_time k A C)

end General.Compressed.ClauseField
