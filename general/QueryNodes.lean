import ScalarAccept

/-! The first three nodes carry tag zero and an extended variable
address. Each later node carries its own tag and the base point. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def nodeCoord (k A C : ℕ) (φ : CNF ℕ) (i c j : ℕ) :=
  let b := side (paddedSize A C φ)
  let m := dim (paddedSize A C φ)
  if decide (3 ≤ j) then
    if decide (c = 0) then j else pointArg (modulus k A C φ) m i (c-1)
  else
    if decide (c = 0) then 0 else
      atGrid k A C φ i (fun r => addrValue b m (b^m) φ j r (c-1))

theorem nodeCoord_time {X : Type} {ι : X ↪ List Bool} {src : X → CNF ℕ} {a c j : X → ℕ}
    (k A C : ℕ) (hφ : ComputableInPolyTime src ι encCNF)
    (hi : ComputableInPolyTime a ι encUnary) (hc : ComputableInPolyTime c ι encUnary)
    (hj : ComputableInPolyTime j ι encUnary) :
    ComputableInPolyTime (fun z => nodeCoord k A C (src z) (a z) (c z) (j z)) ι encUnary := by
  have p := fst ι encUnary
  have d := unary_sub.comp (hc.prod (const 1))
  have tag := decide_eq' hc (const 0)
  have f := atGrid_time k A C hφ hi
    (f := fun z r => let N := paddedSize A C (src z)
                     addrValue (side N) (dim N) (side N ^ dim N) (src z) (j z) r (c z-1))
    (addrValue_time A C (hφ.comp p) (hj.comp p) (snd ι encUnary) (d.comp p))
  exact ComputableInPolyTime.ite (unary_le' (const 3) hj)
    (ComputableInPolyTime.ite tag hj (point_time k A C hφ hi d))
    (ComputableInPolyTime.ite tag (const 0) f)

variable {m q : ℕ} [NeZero q]

theorem marked_eq (h : 3+m ≤ q) (j : Read m) :
    marked (ZMod.finEquiv q).toEquiv.toEmbedding h j = ((finSumFinEquiv j).val : ZMod q) :=
  ZMod.val_injective q ((marked_val h j).trans
    (ZMod.val_natCast_of_lt ((finSumFinEquiv j).isLt.trans_le h)).symm)

theorem nodeCoord_eq (k A C : ℕ) (φ : CNF ℕ)
    (i : Fin (tapesN (scalarPrime k (paddedSize A C φ)) (dim (paddedSize A C φ)+1)))
    (c : Fin (dim (paddedSize A C φ)+1)) (j : Read (dim (paddedSize A C φ)))
    (h : 3+dim (paddedSize A C φ) ≤ scalarPrime k (paddedSize A C φ)) :
    let N := paddedSize A C φ
    let L := layout φ (padded_four A C φ) (paddedSize_length A C φ)
    let e := embed (scalar_bounds k (padded_four A C φ)).1
    let t := marked (ZMod.finEquiv (scalarPrime k N)).toEquiv.toEmbedding h
    (nodeCoord k A C φ i.val c.val (finSumFinEquiv j).val : Scalar k N) =
      L.location e ((tagIndex _).trans t)
        (tailPoint ((tapeIndex _ _).symm i).1) j c := by
  intro N L e t
  cases j with
  | inl j =>
    have hj : ¬ 3 ≤ j.val := not_le.mpr j.isLt
    cases c using Fin.cases with
    | zero =>
      change (nodeCoord k A C φ _ 0 j.val : Scalar k N) = _
      rw [Layout.location,Fin.cons_zero]
      change _ = t (.inl 0)
      rw [show t (.inl 0) = (0 : Scalar k N) from (marked_eq h (.inl 0)).trans
        (show ((0 : ℕ) : Scalar k N) = 0 from Nat.cast_zero)]
      simp [nodeCoord,hj]
    | succ c =>
      change (nodeCoord k A C φ _ (c.val+1) j.val : Scalar k N) = _
      simp only [nodeCoord,hj,decide_false,Bool.false_eq_true,ite_false,Nat.succ_ne_zero,
        Nat.add_sub_cancel,Layout.location,Fin.cons_succ,atGrid,Layout.whereAt]
      rw [← show (fun r : Fin (dim N) =>
        (pointArg (scalarPrime k N) (dim N) i.val r.val : Scalar k N)) =
          tailPoint ((tapeIndex _ _).symm i).1 from funext (pointArg_eq i)]
      refine Residues.cast_grid e (embed_eq _) _ _ _ (fun a => ?_)
      rw [embed_eq,← addr_eq L j a c]
      rfl
  | inr j =>
    have hj : 3 ≤ 3+j.val := Nat.le_add_right _ _
    cases c using Fin.cases with
    | zero =>
      change (nodeCoord k A C φ _ 0 (3+j.val) : Scalar k N) = _
      rw [Layout.location,Fin.cons_zero]
      change _ = t (.inr j)
      rw [show t (.inr j) = ((3+j.val : ℕ) : Scalar k N) from marked_eq h (.inr j)]
      simp [nodeCoord,hj]
    | succ c =>
      change (nodeCoord k A C φ _ (c.val+1) (3+j.val) : Scalar k N) = _
      simp only [nodeCoord,hj,decide_true,ite_true,Nat.succ_ne_zero,decide_false,
        Bool.false_eq_true,ite_false,Nat.add_sub_cancel,Layout.location,Fin.cons_succ]
      exact pointArg_eq i c

end General.Compressed.ClauseField
