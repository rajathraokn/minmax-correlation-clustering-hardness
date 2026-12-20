import ResidueFold

/-! A reusable evaluator for consecutive interpolation nodes. Only
the field operations need modular reduction. All loop bounds are unary. -/
namespace General.Compressed.Residues
open Turing.MultiTapeTM ComputableInPolyTime

def basis (q n i x : ℕ) :=
  product q n fun j => if decide (i = j) then 1
    else mul q (inverse q (sub q i j)) (sub q x j)

def interp (q n : ℕ) (u : ℕ → ℕ) (x : ℕ) :=
  total q n fun i => mul q (u i) (basis q n i x)

/-- Compare in the residue field, so noncanonical natural inputs are allowed. -/
def fits (q d : ℕ) (u : ℕ → ℕ) : Bool :=
  (List.range q).all fun x => decide (interp q (d+1) u x % q = u x % q)

variable {X : Type} {ι : X ↪ List Bool} {q n i x d : X → ℕ} {u : X → ℕ → ℕ}

theorem basis_time (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ a, 0 < q a)
    (hn : ComputableInPolyTime n ι encUnary) (hi : ComputableInPolyTime i ι encUnary)
    (hx : ComputableInPolyTime x ι encUnary) :
    ComputableInPolyTime (fun a => basis (q a) (n a) (i a) (x a)) ι encUnary := by
  have z := fst ι encUnary
  have j := snd ι encUnary
  have field := hq.comp z
  have inv := inverse_time field (fun a => pos a.1) (sub_time field (hi.comp z) j)
  unfold basis
  exact product_time hq pos hn (ComputableInPolyTime.ite (decide_eq' (hi.comp z) j)
    (const 1) (mul_time field inv (sub_time field (hx.comp z) j)))

theorem interp_time (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ a, 0 < q a)
    (hn : ComputableInPolyTime n ι encUnary)
    (hu : ComputableInPolyTime (fun a : X × ℕ => u a.1 a.2) (encProd ι encUnary) encUnary)
    (hx : ComputableInPolyTime x ι encUnary) :
    ComputableInPolyTime (fun a => interp (q a) (n a) (u a) (x a)) ι encUnary := by
  have z := fst ι encUnary
  have b := basis_time (hq.comp z) (fun a => pos a.1) (hn.comp z) (snd ι encUnary) (hx.comp z)
  unfold interp
  exact total_time hq pos hn (mul_time (hq.comp z) hu b)

theorem fits_time (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ a, 0 < q a)
    (hd : ComputableInPolyTime d ι encUnary)
    (hu : ComputableInPolyTime (fun a : X × ℕ => u a.1 a.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun a => fits (q a) (d a) (u a)) ι encBool := by
  have z := fst ι encUnary
  have w := fst (encProd ι encUnary) encUnary
  have y := snd (encProd ι encUnary) encUnary
  have P := interp_time (u := fun a : X × ℕ => u a.1)
    (hq.comp z) (fun a => pos a.1) (unary_add' (hd.comp z) (const 1))
    (hu.comp (w.fst'.prod y)) (snd ι encUnary)
  unfold fits
  exact allWithInput (test := fun a j => decide
    (interp (q a) (d a+1) (u a) j % q a = u a j % q a))
    (unary_range' hq) (decide_eq' (unary_mod' P (hq.comp z)) (unary_mod' hu (hq.comp z)))

end General.Compressed.Residues

namespace General.Compressed.Residues
open Finset Polynomial LineTest
variable {q d : ℕ} [Fact q.Prime]

theorem cast_basis (n i x : ℕ) (hi : i ∈ range n) :
    (basis q n i x : ZMod q) =
      (Lagrange.basis (range n) (fun j : ℕ => (j : ZMod q)) i).eval (x : ZMod q) := by
  rw [basis,cast_product,Lagrange.basis,eval_prod]
  rw [← mul_prod_erase _ _ hi]
  simp only [decide_true,ite_true,Nat.cast_one,one_mul]
  refine prod_congr rfl fun j hj => ?_
  have h := (ne_of_mem_erase hj).symm
  simp [h,cast_mul,cast_inverse,cast_sub,Lagrange.basisDivisor]

theorem cast_interp (n : ℕ) (u : ℕ → ℕ) (x : ℕ) :
    (interp q n u x : ZMod q) =
      (Lagrange.interpolate (range n) (fun i : ℕ => (i : ZMod q))
        (fun i => (u i : ZMod q))).eval (x : ZMod q) := by
  rw [interp,cast_total,Lagrange.interpolate_apply,eval_finsetSum]
  refine sum_congr rfl fun i hi => ?_
  rw [cast_mul,cast_basis _ _ _ hi,eval_mul,eval_C]

theorem fits_iff (hd : d < q) (u : ℕ → ℕ) :
    fits q d u = true ↔ LineTest.Low d (fun x : ZMod q => (u x.val : ZMod q)) := by
  let v : ℕ → ZMod q := fun i => i
  let r : ℕ → ZMod q := fun i => u i
  let s := range (d+1)
  have lt (i : ℕ) (hi : i ∈ s) : i < q := lt_of_lt_of_le (mem_range.mp hi) hd
  have inj : Set.InjOn v s := by
    intro i hi j hj he
    have e := congrArg ZMod.val he
    exact (ZMod.val_natCast_of_lt (lt i hi)).symm.trans
      (e.trans (ZMod.val_natCast_of_lt (lt j hj)))
  have deg (P : (ZMod q)[X]) : P.natDegree ≤ d ↔ P.degree < (s.card : WithBot ℕ) := by
    rw [show s.card = d+1 from card_range _,← Nat.lt_succ_iff]
    by_cases hz : P = 0
    · simp [hz]
    exact natDegree_lt_iff_degree_lt hz
  simp only [fits,List.all_eq_true,List.mem_range,decide_eq_true_eq,equal,cast_interp]
  constructor
  · intro h
    refine ⟨Lagrange.interpolate s v r,(deg _).mpr (Lagrange.degree_interpolate_lt r inj),?_⟩
    intro x
    have e := h x.val x.val_lt
    rw [ZMod.natCast_zmod_val] at e
    exact e
  · rintro ⟨P,hP,h⟩ i hi
    have e : P = Lagrange.interpolate s v r := by
      refine Lagrange.eq_interpolate_of_eval_eq r inj ((deg P).mp hP) ?_
      intro j hj
      simpa only [v,r,ZMod.val_natCast_of_lt (lt j hj)] using h (j : ZMod q)
    change (Lagrange.interpolate s v r).eval (i : ZMod q) = _
    rw [← e,h]
    simp only [ZMod.val_natCast_of_lt hi]

end General.Compressed.Residues
