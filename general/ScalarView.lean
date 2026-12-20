import ScalarIndex
import ScalarBits
import BitTable
import GridRate
import OuterTest

/-! All numerical fields and semantic requirements of OuterTest.
The remaining implementation obligations are query generation and
the local predicate. The line-test premise is separate. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {N : ℕ}

noncomputable def matrix (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N) :
    BitTable (Tape (Scalar k N) (dim N+1)) (Fin (rows k N) × Scalar k N)
      (Vec (Scalar k N) (dim N+1)) (Scalar k N) (Scalar k N → Scalar k N → Scalar k N)
      (width (scalarPrime k N)) (tapesN (scalarPrime k N) (dim N+1))
      (rows k N * scalarPrime k N) (scalarPrime k N ^ (dim N+1)) where
  tape := tapeIndex _ _
  slot := slotIndex _ _
  point := digits _ _
  ask v j := (scalarNodes k φ h size).position v j.1 j.2
  ok := (scalarNodes k φ h size).Accept
  reply j w := w ((scalarNodes k φ h size).r j.1) j.2
  pack := pack
  unpack := unpack _
  enc := symbol
  dec := recover _
  view_id := unpack_pack
  symbol_id := recover_symbol

theorem matrix_yes (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N)
    (yes : φ ∈ ThreeSAT) :
    (matrix k φ h size).test.HasProof (matrix k φ h size).check := by
  apply BitTable.yes
  obtain ⟨f,H⟩ := (scalarNodes k φ h size).complete yes
  refine ⟨f,fun v => ?_⟩
  obtain ⟨w,ok,ag⟩ := H v
  exact ⟨w,ok,fun j => ag j.1 j.2⟩

def LineHyp (a N : ℕ) :=
  Geometric (Scalar (5+a*2) N) (dim N+1) (proofDegree (side N) (dim N))
    (1 / (side N : ℝ)^a) ((1 / (side N : ℝ))/4)

theorem matrix_no (a : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N)
    (no : φ ∉ ThreeSAT) (test : LineHyp a N) :
    (matrix (5+a*2) φ h size).test.SoundOnViews (matrix (5+a*2) φ h size).check
      (1 / (side N : ℝ)) := by
  apply BitTable.no
  intro f w valid
  have b := scalar_outer a h size no test f w valid
  rw [Fintype.card_congr (tapeIndex _ _),Fintype.card_fin] at b
  simp only [Fintype.sum_prod_type, matrix,Nat.cast_mul]
  simpa only [Fintype.sum_prod_type,mul_assoc] using b

theorem width_bound (k : ℕ) (h : 4 ≤ N) :
    width (scalarPrime k N) ≤ (side N)^((19+k)*3) := by
  have b := (scalar_bounds k h).2.2
  rw [pow_mul,pow_succ,pow_two]
  exact Nat.mul_le_mul (Nat.mul_le_mul b b) b

noncomputable def outerTable (k A C : ℕ) (φ : CNF ℕ) :=
  matrix k φ (padded_four A C φ) (paddedSize_length A C φ)

def readRow (q m s j : ℕ) (w : Point) : Point :=
  if decide (s*q ≤ j) then List.replicate (width q) false
  else output q (value q (3+m+j/q) (j%q) w)

def readView (k A C : ℕ) (z : AnswerInput) :=
  readRow (modulus k A C z.1) (dim (paddedSize A C z.1)) (slices k A C z.1) z.2.2.1 z.2.2.2

private theorem cast_r {F S : Type} [Field F] {n d D D' I : ℕ} {φ : CNF ℕ}
    (T : Nodes F S n d D I φ) (e : D = D') :
    (show Nodes F S n d D' I φ from e ▸ T).r = T.r := by
  subst D'
  rfl

theorem read_spec (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N)
    (i j : ℕ) (x : Cube (width (scalarPrime k N))) :
    readRow (scalarPrime k N) (dim N) (rows k N) j (List.ofFn x) =
      List.ofFn ((matrix k φ h size).test.answer i j x) := by
  let q := scalarPrime k N
  by_cases hj : j < rows k N * q
  · have eq : (slotIndex q (rows k N) ((slotIndex q (rows k N)).symm ⟨j,hj⟩)).val = j := by simp
    let s := ((slotIndex q (rows k N)).symm ⟨j,hj⟩).1
    let z := ((slotIndex q (rows k N)).symm ⟨j,hj⟩).2
    change (slotIndex q (rows k N) (s,z)).val = j at eq
    rw [slot_val] at eq
    have div : j / q = s.val := by
      rw [← eq,Nat.add_mul_div_left _ _ (NeZero.pos q),Nat.div_eq_of_lt z.val_lt,zero_add]
    have md : j % q = z.val := by rw [← eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.val_lt]
    have r : ((scalarNodes k φ h size).r s).val = 3+dim N+s.val := by
      simp only [scalarNodes,gridNodes,Layout.nodes,cast_r]
      exact val_fin (q := q) ⟨3+dim N+s.val,by have := (scalar_bounds k h).2.1; unfold q; omega⟩
    rw [readRow,ite_eq_right (by simp; exact hj)]
    change output q (value q (3+dim N+j/q) (j%q) _) =
      List.ofFn (if hj' : j < rows k N*q then symbol
        (unpack q (List.ofFn x) ((scalarNodes k φ h size).r
          ((slotIndex q (rows k N)).symm ⟨j,hj'⟩).1)
          ((slotIndex q (rows k N)).symm ⟨j,hj'⟩).2) else fun _ => false)
    rw [dite_eq_left hj,← output_symbol,unpack,ZMod.val_natCast,r,div,md]
    simp [value,z]
  · have le := Nat.le_of_not_gt hj
    unfold q at le hj
    simp [readRow,matrix,BitTable.test,le,hj,List.ofFn_const]

theorem read_time (k A C : ℕ) :
    ComputableInPolyTime (readView k A C) encAnswerInput encPoint := by
  have z : ComputableInPolyTime (fun x => x) encAnswerInput encAnswerInput := id'
  have hu := (scalarPrime_time k A C).comp z.fst'
  have hj := z.snd'.snd'.fst'
  have hm := (dim_time A C).comp z.fst'
  have hx := z.snd'.snd'.snd'
  have slots := (slots_time k A C).comp z.fst'
  have pos := unary_add' (unary_add' (const 3) hm) (unary_div' hj hu)
  exact ComputableInPolyTime.ite (unary_le' slots hj)
    (ComputableInPolyTime.replicate (width_time hu) (const false))
    (output_time hu (value_time hu pos (unary_mod' hj hu) hx))

/-- The outstanding machine proofs concern only locations and the local predicate. -/
noncomputable def scalarTest (a A C : ℕ)
    (lineTest : ∀ φ, LineHyp a (paddedSize A C φ))
    (ask : ComputableInPolyTime (fun z : CNF ℕ × Pos =>
      (outerTable (5+a*2) A C z.1).test.atPos z.2) (encProd encCNF encPos) encUnary)
    (check : ComputableInPolyTime (fun z : ViewInput =>
      (outerTable (5+a*2) A C z.1).check z.2.1 z.2.2) encViewInput encBool) :
    OuterTest (fun φ => width (modulus (5+a*2) A C φ))
      (fun φ => 1 / (side (paddedSize A C φ) : ℝ)) where
  test φ := (outerTable (5+a*2) A C φ).test
  accept φ := (outerTable (5+a*2) A C φ).check
  read := readView (5+a*2) A C
  dim := width_time (scalarPrime_time _ A C)
  tapes := tapes_time _ A C
  slots := slots_time _ A C
  positive φ := by
    let k := 5+a*2
    let n := paddedSize A C φ
    have q : 0 < scalarPrime k n := (primeFact k n).out.pos
    have l : 0 < side n := lt_of_lt_of_le (by decide : 0 < 2) (side_large (padded_four A C φ))
    change 0 < tapesN (scalarPrime k n) (dim n+1) ∧ 0 < rows k n * scalarPrime k n
    unfold tapesN rows
    constructor <;> positivity
  query := ask
  check := check
  decode := read_time _ _ _
  spec φ := read_spec (5+a*2) φ (padded_four A C φ) (paddedSize_length A C φ)
  yes φ := matrix_yes (5+a*2) φ (padded_four A C φ) (paddedSize_length A C φ)
  no φ hn := matrix_no a φ (padded_four A C φ) (paddedSize_length A C φ) hn (lineTest φ)

end General.Compressed.ClauseField
