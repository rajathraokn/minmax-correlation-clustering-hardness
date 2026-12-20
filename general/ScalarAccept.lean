import TableEquation

/-! Uniform acceptance for every tape index and every binary view. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

private def special {F S : Type} [Field F] {n l D I : ℕ} {φ : CNF ℕ}
    (T : Nodes F S n l D I φ) (x : Vec F n) (p : F → F → F) :=
  T.check x (fun t => p t.val 0)

private theorem cast_special {F S : Type} [Field F] {n l D D' I : ℕ} {φ : CNF ℕ}
    (T : Nodes F S n l D I φ) (e : D = D') (x : Vec F n) (p : F → F → F) :
    special (show Nodes F S n l D' I φ from e ▸ T) x p ↔ special T x p := by
  subst D'
  rfl

theorem marked_val {m q : ℕ} [NeZero q] (h : 3+m ≤ q) (j : Read m) :
    (marked (ZMod.finEquiv q).toEquiv.toEmbedding h j).val = (finSumFinEquiv j).val :=
  val_fin (q := q) ⟨_,(finSumFinEquiv j).isLt.trans_le h⟩

private theorem special_eqn {N : ℕ} (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N)
    (size : (encCNF φ).length ≤ N) (x : Vec (Scalar k N) (dim N+1)) (bits : Point) :
    special (scalarNodes k φ h size) x (unpack _ bits) ↔
      (layout φ h size).equation (embed (scalar_bounds k h).1) (tailPoint x)
        (fun j => (value (scalarPrime k N) (finSumFinEquiv j).val 0 bits : Scalar k N)) = 0 := by
  simp only [scalarNodes,gridNodes,Layout.nodes,cast_special]
  simp only [special,Forced.nodes,Layout.forced,unpack,marked_val,ZMod.val_zero]
  rfl

theorem residual_eq (k A C : ℕ) (φ : CNF ℕ) (i : ℕ) (bits : Point) :
    residualCheck k A C φ i bits =
      if decide (tapesN (modulus k A C φ) (radius A C φ) ≤ i) then false
      else verify k A C φ i bits := by
  unfold residualCheck
  split
  next hi =>
    rw [ite_eq_right (by simp [not_le.mpr hi])]
    apply Bool.eq_iff_iff.mpr
    simp only [verify,decide_eq_true_eq]
    let N := paddedSize A C φ
    let q := scalarPrime k N
    let u : Fin (tapesN q (dim N+1)) := ⟨i,hi⟩
    have h := padded_four A C φ
    have size := paddedSize_length A C φ
    have eq := eqn_correct (scalar_bounds k h).1 φ (layout φ h size)
      (pointArg q (dim N) i) (fun j => value q j 0 bits)
    rw [show (fun j : Fin (dim N) => (pointArg q (dim N) i j.val : ZMod q)) =
      tailPoint ((tapeIndex q (dim N+1)).symm u).1 from funext (pointArg_eq u)] at eq
    exact (special_eqn k φ h size ((tapeIndex q (dim N+1)).symm u).1 bits).trans eq.symm
  next hi => simp [not_lt.mp hi]

theorem residual_time (k A C : ℕ) :
    ComputableInPolyTime (fun z : ViewInput => residualCheck k A C z.1 z.2.1 z.2.2)
      encViewInput encBool := by
  simp_rw [residual_eq]
  have z : ComputableInPolyTime (fun x => x) encViewInput encViewInput := id'
  exact ComputableInPolyTime.ite (unary_le' ((tapes_time k A C).comp z.fst') z.snd'.fst')
    (const false) (verify_time k A C)

theorem scalar_accept_time (k A C : ℕ) :
    ComputableInPolyTime (fun z : ViewInput => (outerTable k A C z.1).check z.2.1 z.2.2)
      encViewInput encBool :=
  accept_time k A C (residual_time k A C)

end General.Compressed.ClauseField
