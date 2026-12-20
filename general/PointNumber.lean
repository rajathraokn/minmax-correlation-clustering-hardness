import GridEval

/-! A bounded accumulator for base-q point numbers. Taking the sum
modulo the size of the point space leaves the final index unchanged. -/
namespace General.Compressed.ClauseField
open LineTest Turing.MultiTapeTM ComputableInPolyTime Finset

def number (q n : ℕ) (u : ℕ → ℕ) :=
  Residues.total (q^n) n (fun i => (u i % q) * q^(min n i)) % (q^n)

theorem number_eq {q n : ℕ} [NeZero q] (u : ℕ → ℕ) (x : Vec (ZMod q) n)
    (hu : ∀ i : Fin n, (u i.val : ZMod q) = x i) :
    number q n u = (digits q n x).val := by
  unfold number
  rw [← ZMod.val_natCast]
  have e : (Residues.total (q^n) n (fun i => (u i % q) * q^(min n i)) : ZMod (q^n)) =
      ((digits q n x).val : ZMod (q^n)) := by
    rw [Residues.cast_total,← Fin.sum_univ_eq_sum_range,index_val,Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [min_eq_right i.isLt.le,← hu i,ZMod.val_natCast]
  rw [e,ZMod.val_natCast_of_lt (digits q n x).isLt]

theorem number_time {X : Type} {ι : X ↪ List Bool} {q n : X → ℕ} {u : X → ℕ → ℕ}
    (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ x, 0 < q x)
    (hn : ComputableInPolyTime n ι encUnary)
    (hc : ComputableInPolyTime (fun x => q x ^ n x) ι encUnary)
    (hu : ComputableInPolyTime (fun z : X × ℕ => u z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun x => number (q x) (n x) (u x)) ι encUnary := by
  have p := fst ι encUnary
  have b : PolyBounded (fun z : X × ℕ => (encProd ι encUnary z).length)
      (fun z => q z.1 ^ n z.1) := by simpa using (hc.comp p).polyBounded_length
  have r := power_time (hq.comp p) (unary_min.comp ((hn.comp p).prod (snd ι encUnary)))
    (fun z => pos z.1) (b.mono (fun z => Nat.pow_le_pow_right (pos z.1)
      (min_le_left (n z.1) z.2)))
  exact unary_mod' (Residues.total_time hc (fun z => pow_pos (pos z) _) hn
    (f := fun z i => (u z i % q z) * q z ^ min (n z) i)
    (unary_mul' (unary_mod' hu (hq.comp p)) r)) hc

end General.Compressed.ClauseField
