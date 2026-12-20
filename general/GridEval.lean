import ResidueFit
import ScalarIndex

/-! Compute the canonical low-degree extension directly from the
indexed table. The exponent in digit extraction is capped even on
invalid coordinates so that every auxiliary machine is total. -/
namespace General.Compressed.Residues
open ClauseField Turing.MultiTapeTM ComputableInPolyTime Finset Polynomial

def digit (b m r i : ℕ) := (r / b^(min m i)) % b

def grid (q b m : ℕ) (u x : ℕ → ℕ) :=
  total q (b^m) fun r => mul q (u r)
    (product q m fun i => basis q b (digit b m r i) (x i))

variable {q b m : ℕ} [Fact q.Prime]

theorem digit_eq (a : Address b m) (i : Fin m) :
    digit b m (finFunctionFinEquiv a).val i.val = (a i).val := by
  rw [digit,min_eq_right i.isLt.le]
  exact congrArg (fun z : Address b m => (z i).val) (finFunctionFinEquiv.symm_apply_apply a)

theorem basis_fin (e : Fin b ↪ ZMod q) (he : ∀ i, e i = (i.val : ZMod q))
    (i : Fin b) (x : ℕ) :
    (basis q b i.val x : ZMod q) = (Lagrange.basis univ e i).eval (x : ZMod q) := by
  rw [basis,cast_product,← Fin.prod_univ_eq_prod_range,Lagrange.basis,eval_prod]
  rw [← mul_prod_erase _ _ (mem_univ i)]
  simp only [decide_true,ite_true,Nat.cast_one,one_mul]
  refine prod_congr rfl fun j hj => ?_
  have h : i.val ≠ j.val := fun H => (ne_of_mem_erase hj).symm (Fin.ext H)
  simp [h,cast_mul,cast_inverse,cast_sub,Lagrange.basisDivisor,he]

theorem cast_grid (e : Fin b ↪ ZMod q) (he : ∀ i, e i = (i.val : ZMod q))
    (u x : ℕ → ℕ) (f : Address b m → ZMod q)
    (hu : ∀ a, (u (finFunctionFinEquiv a).val : ZMod q) = f a) :
    (grid q b m u x : ZMod q) = MvPolynomial.eval (fun i => (x i.val : ZMod q)) (extend e f) := by
  rw [extend_all,Cslib.Code.lowDegreeExtension,grid,cast_total,← Fin.sum_univ_eq_sum_range,
    ← Equiv.sum_comp (finFunctionFinEquiv (m := b) (n := m))]
  refine sum_congr rfl fun a _ => ?_
  rw [cast_mul,hu,cast_product,← Fin.prod_univ_eq_prod_range]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [digit_eq,basis_fin e he]

variable {X : Type} {ι : X ↪ List Bool} {p l n r i : X → ℕ}
    {f x : X → ℕ → ℕ}

theorem digit_time (base : ComputableInPolyTime l ι encUnary) (pos : ∀ a, 0 < l a)
    (dim : ComputableInPolyTime n ι encUnary)
    (cap : ComputableInPolyTime (fun a => l a ^ n a) ι encUnary)
    (index : ComputableInPolyTime r ι encUnary) (coord : ComputableInPolyTime i ι encUnary) :
    ComputableInPolyTime (fun a => digit (l a) (n a) (r a) (i a)) ι encUnary := by
  have b : PolyBounded (fun a => (ι a).length) (fun a => l a ^ n a) := by
    simpa using cap.polyBounded_length
  have h := power_time base (unary_min.comp (dim.prod coord)) pos
    (b.mono (fun a => Nat.pow_le_pow_right (pos a) (min_le_left (n a) (i a))))
  exact unary_mod' (unary_div' index h) base

theorem grid_time (prime : ComputableInPolyTime p ι encUnary) (hp : ∀ a, 0 < p a)
    (base : ComputableInPolyTime l ι encUnary) (hl : ∀ a, 0 < l a)
    (dim : ComputableInPolyTime n ι encUnary)
    (cap : ComputableInPolyTime (fun a => l a ^ n a) ι encUnary)
    (table : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2) (encProd ι encUnary) encUnary)
    (point : ComputableInPolyTime (fun z : X × ℕ => x z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun a => grid (p a) (l a) (n a) (f a) (x a)) ι encUnary := by
  have z := fst ι encUnary
  have v := fst (encProd ι encUnary) encUnary
  have j := snd (encProd ι encUnary) encUnary
  have dig := digit_time (base.comp v.fst') (fun a => hl a.1.1) (dim.comp v.fst')
    (cap.comp v.fst') v.snd' j
  have weight := basis_time (prime.comp v.fst') (fun a => hp a.1.1)
    (base.comp v.fst') dig (point.comp (v.fst'.prod j))
  unfold grid
  exact total_time prime hp cap (mul_time (prime.comp z) table
    (product_time (prime.comp z) (fun a => hp a.1) (dim.comp z) weight))

end General.Compressed.Residues
