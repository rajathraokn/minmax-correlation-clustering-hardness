import TableInput

/-! Compute the local equation from three literal values and one
quotient per coordinate. The coefficient tables depend on the input
and tape only. The word is used just at the prescribed nodes. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def lhs (q A : ℕ) (B C Y : ℕ → ℕ) :=
  Residues.mul q A (Residues.product q 3 fun j => B j * Y j + C j)

def rhs (q b m : ℕ) (x Y : ℕ → ℕ) :=
  Residues.total q m fun i => Residues.mul q
    (Residues.product q b fun j => Residues.sub q (x i) j) (Y (3+i))

def verify (k A C : ℕ) (φ : CNF ℕ) (i : ℕ) (bits : Point) :=
  let q := modulus k A C φ
  let b := side (paddedSize A C φ)
  let m := dim (paddedSize A C φ)
  let read := fun j => value q j 0 bits
  let g := atGrid k A C φ i
  decide (lhs q (g (flag φ)) (fun j => g (slope φ j)) (fun j => g (offsetValue q φ j)) read % q =
    rhs q b m (pointArg q m i) read % q)

variable {X : Type} {ι : X ↪ List Bool} {q b m a : X → ℕ} {B C Y x : X → ℕ → ℕ}

theorem lhs_time (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ z, 0 < q z)
    (ha : ComputableInPolyTime a ι encUnary)
    (hb : ComputableInPolyTime (fun z : X × ℕ => B z.1 z.2) (encProd ι encUnary) encUnary)
    (hc : ComputableInPolyTime (fun z : X × ℕ => C z.1 z.2) (encProd ι encUnary) encUnary)
    (hy : ComputableInPolyTime (fun z : X × ℕ => Y z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun z => lhs (q z) (a z) (B z) (C z) (Y z)) ι encUnary :=
  Residues.mul_time hq ha (Residues.product_time hq pos (const 3)
    (unary_add' (unary_mul' hb hy) hc))

theorem rhs_time (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ z, 0 < q z)
    (hb : ComputableInPolyTime b ι encUnary) (hm : ComputableInPolyTime m ι encUnary)
    (hx : ComputableInPolyTime (fun z : X × ℕ => x z.1 z.2) (encProd ι encUnary) encUnary)
    (hy : ComputableInPolyTime (fun z : X × ℕ => Y z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun z => rhs (q z) (b z) (m z) (x z) (Y z)) ι encUnary := by
  have p := fst ι encUnary
  have z := fst (encProd ι encUnary) encUnary
  have prod := Residues.product_time (u := fun u : X × ℕ => q u.1) (hq.comp p) (fun u => pos u.1) (hb.comp p)
    (f := fun u j => Residues.sub (q u.1) (x u.1 u.2) j)
    (Residues.sub_time (hq.comp z.fst') (hx.comp z) (snd _ _))
  exact Residues.total_time hq pos hm (Residues.mul_time (hq.comp p) prod
    (hy.comp (p.prod (unary_add' (const 3) (snd _ _)))))

set_option maxHeartbeats 900000 in
theorem verify_time (k A C : ℕ) :
    ComputableInPolyTime (fun z : ViewInput => verify k A C z.1 z.2.1 z.2.2)
      encViewInput encBool := by
  have z : ComputableInPolyTime (fun x => x) encViewInput encViewInput := id'
  have p := fst encViewInput encUnary
  have j := snd encViewInput encUnary
  have t := fst (encProd encViewInput encUnary) encUnary
  have r := snd (encProd encViewInput encUnary) encUnary
  have hq : ComputableInPolyTime (fun v : ViewInput => modulus k A C v.1)
      encViewInput encUnary := (scalarPrime_time k A C).comp z.fst'
  have pos (v : ViewInput) : 0 < modulus k A C v.1 := (primeFact k (paddedSize A C v.1)).out.pos
  have read := value_time (hq.comp p) j (const 0) (z.snd'.snd'.comp p)
  have l := lhs_time (X := ViewInput) hq pos
    (atGrid_time k A C z.fst' z.snd'.fst' (f := fun u : ViewInput => flag u.1)
      (flag_time (z.fst'.comp p) j))
    (B := fun u i => atGrid k A C u.1 u.2.1 (slope u.1 i))
    (C := fun u i => atGrid k A C u.1 u.2.1 (offsetValue (modulus k A C u.1) u.1 i))
    (Y := fun u i => value (modulus k A C u.1) i 0 u.2.2)
    (atGrid_time k A C p.fst' p.snd'.fst' (f := fun u : ViewInput × ℕ => slope u.1.1 u.2) (slope_time t.fst'.fst' t.snd' r))
    (atGrid_time k A C p.fst' p.snd'.fst'
      (f := fun u : ViewInput × ℕ => offsetValue (modulus k A C u.1.1) u.1.1 u.2)
      (offsetValue_time (hq.comp t.fst') t.fst'.fst' t.snd' r)) read
  have rr := rhs_time (X := ViewInput) hq pos ((side_time A C).comp z.fst') ((dim_time A C).comp z.fst')
    (x := fun u => pointArg (modulus k A C u.1) (dim (paddedSize A C u.1)) u.2.1)
    (Y := fun u i => value (modulus k A C u.1) i 0 u.2.2)
    (point_time k A C p.fst' p.snd'.fst' j) read
  exact decide_eq' (unary_mod' l hq) (unary_mod' rr hq)

section
open MvPolynomial Finset
variable {b m q : ℕ} [Fact q.Prime]

def embed (h : b ≤ q) : Fin b ↪ ZMod q :=
  (Fin.castLEEmb h).trans (ZMod.finEquiv q).toEquiv.toEmbedding

theorem embed_eq (h : b ≤ q) (i : Fin b) : embed h i = (i.val : ZMod q) :=
  ZMod.val_injective q ((val_fin (q := q) ⟨i.val,i.isLt.trans_le h⟩).trans
    (ZMod.val_natCast_of_lt (i.isLt.trans_le h)).symm)

theorem eqn_correct (h : b ≤ q) (φ : CNF ℕ) (L : Layout φ b m)
    (x Y : ℕ → ℕ) :
    let g := fun f => Residues.grid q b m f x
    (lhs q (g (flag φ)) (fun j => g (slope φ j)) (fun j => g (offsetValue q φ j)) Y % q =
      rhs q b m x Y % q) ↔
      L.equation (embed h) (fun i => (x i.val : ZMod q))
        (fun j => (Y (finSumFinEquiv j).val : ZMod q)) = 0 := by
  intro g
  rw [Residues.equal,lhs,rhs,Layout.equation,sub_eq_zero,Residues.cast_mul,
    Residues.cast_product,Residues.cast_total,← Fin.prod_univ_eq_prod_range,
    ← Fin.sum_univ_eq_sum_range]
  have act : (g (flag φ) : ZMod q) =
      eval (fun i => (x i.val : ZMod q)) (active φ m (embed h)) :=
    Residues.cast_grid (embed h) (embed_eq h) _ x _ (flag_eq φ)
  apply iff_of_eq
  congr 1
  · rw [act]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have sl := Residues.cast_grid (embed h) (embed_eq h) _ x _ (slope_eq (q := q) (m := m) φ j)
    have off := Residues.cast_grid (embed h) (embed_eq h) _ x _ (offset_eq (q := q) (m := m) φ j)
    rw [Nat.cast_add,Nat.cast_mul]
    unfold g
    rw [sl,off]
    rfl
  · refine sum_congr rfl fun i _ => ?_
    rw [Residues.cast_mul,Residues.cast_product,← Fin.prod_univ_eq_prod_range,
      factor,map_prod,sides,prod_map]
    congr 1
    · refine prod_congr rfl fun j _ => ?_
      rw [Residues.cast_sub,map_sub,eval_X,eval_C,embed_eq]

end
end General.Compressed.ClauseField
