import ResidueFit
import ScalarView

/-! All tests on a scalar view except the input-specific residual.
The machine tests every ordinary row and the single distinguished column.
A malformed cell is decoded exactly as in the answer machine. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def degrees (q s m d : ℕ) (w : Point) : Bool :=
  ((List.range s).all fun i => Residues.fits q d fun z => value q (3+m+i) z w) &&
    Residues.fits q (d*(3+m)) fun t => value q t 0 w

variable {X : Type} {ι : X ↪ List Bool} {q s m d : X → ℕ} {w : X → Point}

theorem degrees_time (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ a, 0 < q a)
    (hs : ComputableInPolyTime s ι encUnary) (hm : ComputableInPolyTime m ι encUnary)
    (hd : ComputableInPolyTime d ι encUnary) (hw : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun a => degrees (q a) (s a) (m a) (d a) (w a)) ι encBool := by
  have b := fst ι encUnary
  have c := fst (encProd ι encUnary) encUnary
  have off := unary_add' (const 3) hm
  have row := unary_add' (off.comp b) (snd ι encUnary)
  unfold degrees
  refine bool_and' (allWithInput (test := fun a i =>
    Residues.fits (q a) (d a) fun z => value (q a) (3+m a+i) z (w a))
    (unary_range' hs) ?_) ?_
  · exact Residues.fits_time (hq.comp b) (fun a => pos a.1) (hd.comp b)
      (value_time (hq.comp c.fst') (row.comp c) (snd _ _) (hw.comp c.fst'))
  · exact Residues.fits_time hq pos (unary_mul' hd off)
      (value_time (hq.comp b) (snd _ _) (const 0) (hw.comp b))

theorem proofDegree_time {b : X → ℕ} (hb : ComputableInPolyTime b ι encUnary)
    (hm : ComputableInPolyTime m ι encUnary) :
    ComputableInPolyTime (fun a => proofDegree (b a) (m a)) ι encUnary := by
  have p := unary_mul' hm hb
  exact unary_add' (unary_add' p (unary_mul' (const 3) (unary_add' p (unary_mul' p p))))
    (unary_add' hm (const 1))

def widthOK (φ : CNF ℕ) := φ.all fun c => decide (c.length ≤ 3)

theorem widthOK_time : ComputableInPolyTime widthOK encCNF encBool := by
  let e := encList (encProd encNat encBool)
  exact allWithInput (test := fun (_ : CNF ℕ) (c : Clause ℕ) => decide (c.length ≤ 3))
    (list := fun φ => φ) (show ComputableInPolyTime (fun φ => φ) encCNF (encList e) from id')
    (unary_le' (length_list' (snd encCNF e)) (const 3))

variable {N : ℕ}

private theorem rec_row {F S : Type} [Field F] {n l D D' I : ℕ} {φ : CNF ℕ}
    (T : Nodes F S n l D I φ) (e : D = D') :
    (show Nodes F S n l D' I φ from e ▸ T).r = T.r := by
  subst D'
  rfl

theorem scalar_row (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N)
    (i : Fin (rows k N)) :
    ((scalarNodes k φ h size).r i).val = 3+dim N+i.val := by
  simp only [scalarNodes,gridNodes,Layout.nodes,rec_row]
  exact val_fin (q := scalarPrime k N) ⟨3+dim N+i.val,by have := (scalar_bounds k h).2.1; omega⟩

theorem degrees_spec {p s m d : ℕ} [Fact p.Prime] (row : d < p) (col : d*(3+m) < p)
    (r : Fin s → ZMod p) (hr : ∀ i, (r i).val = 3+m+i.val) (bits : Point) :
    degrees p s m d bits = true ↔
      (∀ i, LineTest.Low d (unpack p bits (r i))) ∧
      LineTest.Low (d*(3+m)) (fun t => unpack p bits t 0) := by
  have E (i : Fin s) : unpack p bits (r i) =
      fun z => (value p (3+m+i.val) z.val bits : ZMod p) := by
    funext z
    rw [unpack,hr]
  simp only [degrees,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Residues.fits_iff row,Residues.fits_iff col,E]
  refine and_congr ?_ ?_
  · exact ⟨fun H i => H i.val i.isLt,fun H i hi => H ⟨i,hi⟩⟩
  · simp only [unpack,ZMod.val_zero]

theorem degrees_iff (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N)
    (bits : Point) :
    degrees (scalarPrime k N) (rows k N) (dim N) (proofDegree (side N) (dim N)) bits = true ↔
      (∀ i, LineTest.Low (proofDegree (side N) (dim N))
        (unpack (scalarPrime k N) bits ((scalarNodes k φ h size).r i))) ∧
      LineTest.Low (proofDegree (side N) (dim N)*(3+dim N))
        (fun t => unpack (scalarPrime k N) bits t 0) := by
  have hl := side_large h
  have hd := degree_bounds _ _ hl (dim_small N)
  have room : (side N)^16 < scalarPrime k N := by
    have := (scalar_bounds k h).2.1
    have le : (side N)^16 ≤ rows k N := Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ 16+k)
    omega
  have row := hd.1.trans_lt ((Nat.pow_le_pow_right (by omega) (by decide : 10 ≤ 16)).trans_lt room)
  have col := hd.2.2.1.trans_lt ((Nat.pow_le_pow_right (by omega) (by decide : 13 ≤ 16)).trans_lt room)
  exact degrees_spec row col _ (scalar_row k φ h size) bits

def checks (k A C : ℕ) (φ : CNF ℕ) (bits : Point) :=
  widthOK φ && degrees (modulus k A C φ) (slices k A C φ)
    (dim (paddedSize A C φ)) (proofDegree (side (paddedSize A C φ)) (dim (paddedSize A C φ))) bits

theorem checks_time (k A C : ℕ) :
    ComputableInPolyTime (fun z : ViewInput => checks k A C z.1 z.2.2) encViewInput encBool := by
  have z : ComputableInPolyTime (fun x => x) encViewInput encViewInput := id'
  have m := (dim_time A C).comp z.fst'
  exact bool_and' (widthOK_time.comp z.fst') (degrees_time
    ((scalarPrime_time k A C).comp z.fst') (fun a => (primeFact k (paddedSize A C a.1)).out.pos)
    ((rows_time k A C).comp z.fst') m (proofDegree_time ((side_time A C).comp z.fst') m)
    z.snd'.snd')

/- Only the equation on the prescribed nodes is left. The tape bound
rejects malformed tape indices independently of the view bits. -/
open Classical in
noncomputable def residualCheck (k A C : ℕ) (φ : CNF ℕ) (i : ℕ) (bits : Point) : Bool :=
  let T := scalarNodes k φ (padded_four A C φ) (paddedSize_length A C φ)
  let B := outerTable k A C φ
  if h : i < tapesN (modulus k A C φ) (radius A C φ) then
    decide (T.check (B.tape.symm ⟨i,h⟩).1 (fun t => B.unpack bits t.val 0))
  else false

theorem check_split (k A C : ℕ) (φ : CNF ℕ) (i : ℕ) (bits : Point) :
    (outerTable k A C φ).check i bits =
      (checks k A C φ bits && residualCheck k A C φ i bits) := by
  apply Bool.eq_iff_iff.mpr
  by_cases hi : i < tapesN (modulus k A C φ) (radius A C φ)
  · let B := outerTable k A C φ
    have e := B.check_at (B.tape.symm ⟨i,hi⟩) bits
    rw [Equiv.apply_symm_apply] at e
    change B.check i bits = true ↔ _
    rw [e]
    simp only [residualCheck,hi,dite_true,Bool.and_eq_true,decide_eq_true_eq]
    simp only [checks,widthOK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,modulus,slices]
    rw [degrees_iff k φ (padded_four A C φ) (paddedSize_length A C φ) bits]
    simp only [and_assoc]
    rfl
  · unfold modulus radius at hi
    simp [BitTable.check,residualCheck,modulus,radius,hi]

theorem accept_time (k A C : ℕ)
    (res : ComputableInPolyTime (fun z : ViewInput => residualCheck k A C z.1 z.2.1 z.2.2)
      encViewInput encBool) :
    ComputableInPolyTime (fun z : ViewInput => (outerTable k A C z.1).check z.2.1 z.2.2)
      encViewInput encBool := by
  simp_rw [check_split]
  exact bool_and' (checks_time k A C) res

end General.Compressed.ClauseField
