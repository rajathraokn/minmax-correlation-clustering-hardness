import QueryCurve
import PointNumber

/-! Evaluate the moving slice, including both seed vectors and
the inner line parameter, then number the resulting point. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def shift (q n i c z : ℕ) :=
  let r := q^n
  let w := i % (r*r)
  Residues.digit q n (w/r) c + z * Residues.digit q n (w%r) c

theorem shift_eq {q n : ℕ} [Fact q.Prime] (i : Fin (tapesN q n)) (c : Fin n) (z : ZMod q) :
    (shift q n i.val c.val z.val : ZMod q) = line ((tapeIndex q n).symm i).2 z c := by
  let w := finProdFinEquiv.symm (finProdFinEquiv.symm i).2
  change _ = (digits q n).symm w.1 c + z * (digits q n).symm w.2 c
  rw [← ZMod.natCast_zmod_val ((digits q n).symm w.1 c),
    ← ZMod.natCast_zmod_val ((digits q n).symm w.2 c),digit_at,digit_at]
  simp only [shift,Residues.digit,min_eq_right c.isLt.le,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_zmod_val]
  rfl

theorem shift_time {X : Type} {ι : X ↪ List Bool} {q n i c z : X → ℕ}
    (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ x, 0 < q x)
    (hn : ComputableInPolyTime n ι encUnary)
    (hr : ComputableInPolyTime (fun x => q x ^ n x) ι encUnary)
    (hi : ComputableInPolyTime i ι encUnary) (hc : ComputableInPolyTime c ι encUnary)
    (hz : ComputableInPolyTime z ι encUnary) :
    ComputableInPolyTime (fun x => shift (q x) (n x) (i x) (c x) (z x)) ι encUnary := by
  have w := unary_mod' hi (unary_mul' hr hr)
  exact unary_add' (Residues.digit_time hq pos hn hr (unary_div' w hr) hc)
    (unary_mul' hz (Residues.digit_time hq pos hn hr (unary_mod' w hr) hc))

def coordinate (k A C : ℕ) (φ : CNF ℕ) (i s z c : ℕ) :=
  let q := modulus k A C φ
  let D := 3+dim (paddedSize A C φ)
  Residues.interp q D (nodeCoord k A C φ i c) (D+s) +
    Residues.product q D (fun j => Residues.sub q (D+s) j) *
      shift q (radius A C φ) i c z

variable {X : Type} {ι : X ↪ List Bool} {src : X → CNF ℕ} {a s z c j : X → ℕ}

theorem coordinate_time (k A C : ℕ) (hφ : ComputableInPolyTime src ι encCNF)
    (hi : ComputableInPolyTime a ι encUnary) (hs : ComputableInPolyTime s ι encUnary)
    (hz : ComputableInPolyTime z ι encUnary) (hc : ComputableInPolyTime c ι encUnary) :
    ComputableInPolyTime (fun u => coordinate k A C (src u) (a u) (s u) (z u) (c u))
      ι encUnary := by
  have p := fst ι encUnary
  have hq : ComputableInPolyTime (fun u => modulus k A C (src u)) ι encUnary :=
    (scalarPrime_time k A C).comp hφ
  have pos (u : X) : 0 < modulus k A C (src u) := (primeFact k (paddedSize A C (src u))).out.pos
  have D := unary_add' (const 3) ((dim_time A C).comp hφ)
  have t := unary_add' D hs
  have w := Residues.interp_time hq pos D (u := fun u => nodeCoord k A C (src u) (a u) (c u))
    (nodeCoord_time k A C (hφ.comp p) (hi.comp p) (hc.comp p) (snd _ _)) t
  have l := Residues.product_time hq pos D
    (f := fun u j => Residues.sub (modulus k A C (src u)) (3+dim (paddedSize A C (src u))+s u) j)
    (Residues.sub_time (hq.comp p) (t.comp p) (snd _ _))
  exact unary_add' w (unary_mul' l (shift_time hq pos
    (unary_add' ((dim_time A C).comp hφ) (const 1)) ((space_time k A C).comp hφ) hi hc hz))

theorem coordinate_eq (k A C : ℕ) (φ : CNF ℕ)
    (i : Fin (tapesN (scalarPrime k (paddedSize A C φ)) (dim (paddedSize A C φ)+1)))
    (s : Fin (rows k (paddedSize A C φ))) (z : Scalar k (paddedSize A C φ))
    (c : Fin (dim (paddedSize A C φ)+1)) :
    (coordinate k A C φ i.val s.val z.val c.val : Scalar k (paddedSize A C φ)) =
      (scalarNodes k φ (padded_four A C φ) (paddedSize_length A C φ)).position
        ((tapeIndex _ _).symm i) s z c := by
  let N := paddedSize A C φ
  let T := scalarNodes k φ (padded_four A C φ) (paddedSize_length A C φ)
  have row : ((3+dim N+s.val : ℕ) : Scalar k N) = T.r s := by
    rw [← scalar_row k φ (padded_four A C φ) (paddedSize_length A C φ) s]
    exact ZMod.natCast_zmod_val _
  simp only [coordinate,modulus,radius]
  rw [Nat.cast_add,Nat.cast_mul,scalar_axis k A C φ i c,scalar_scale k φ (padded_four A C φ) (paddedSize_length A C φ),
    shift_eq i c z,row]
  rfl

end General.Compressed.ClauseField
