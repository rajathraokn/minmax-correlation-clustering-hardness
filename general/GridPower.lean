import GridNodes
import ModRun

/-! A fixed exponent k reserves a factor L^k for the error analysis.
Only the required weak line-test parameters can necessitate a larger field. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

theorem degree_bounds (L m : ℕ) (hL : 2 ≤ L) (hm : m ≤ L + 1) :
    proofDegree L m ≤ L ^ 10 ∧ errorDegree L m ≤ L ^ 16 ∧
    proofDegree L m * (3 + m) ≤ L ^ 13 ∧ 3 + m ≤ L ^ 3 := by
  let B := m * L
  let p := proofDegree L m
  let I := errorDegree L m
  have hB : B = m * L := rfl
  have hp : p = selectorDegree B B + (m+1) := rfl
  have hI : I = max (selectorDegree B p) (L+p) := rfl
  have hL0 : 0 < L := by omega
  have mono : ∀ {a b : ℕ}, a ≤ b → L ^ a ≤ L ^ b :=
    fun h => Nat.pow_le_pow_right hL0 h
  have h2 : 4 ≤ L ^ 2 := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ L ^ 2 := Nat.pow_le_pow_left hL 2
  have h3 : 8 ≤ L ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ L ^ 3 := Nat.pow_le_pow_left hL 3
  have h4 : 16 ≤ L ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ L ^ 4 := Nat.pow_le_pow_left hL 4
  -- basic monotone products
  have hmL  : m * L ≤ (L + 1) * L := Nat.mul_le_mul hm le_rfl
  have hLsq : 2 * L ≤ L * L := Nat.mul_le_mul hL le_rfl
  have hL2L : 2 * L ^ 2 ≤ L * L ^ 2 := Nat.mul_le_mul hL le_rfl
  -- 3 + m ≤ L^3 and B ≤ L^3
  have hm3 : 3 + m ≤ L ^ 3 := by linarith
  have hB3 : B ≤ L ^ 3 := by rw [hB]; linarith
  -- p ≤ L^10
  have hBB  : B * B ≤ L ^ 3 * L ^ 3 := Nat.mul_le_mul hB3 hB3
  have h36  : L ^ 3 ≤ L ^ 6 := mono (by norm_num)
  have hL6  : L ≤ L ^ 6 := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ 6 := mono (by norm_num)
  have h10  : 16 * L ^ 6 ≤ L ^ 4 * L ^ 6 := Nat.mul_le_mul h4 le_rfl
  have hP : p ≤ L ^ 10 := by
    simp only [selectorDegree] at hp
    linarith
  -- I ≤ L^16
  have hpB   : p * B ≤ L ^ 10 * L ^ 3 := Nat.mul_le_mul hP hB3
  have h313  : L ^ 3 ≤ L ^ 13 := mono (by norm_num)
  have h613  : L ^ 6 ≤ L ^ 13 := mono (by norm_num)
  have h1013 : L ^ 10 ≤ L ^ 13 := mono (by norm_num)
  have h16   : 8 * L ^ 13 ≤ L ^ 3 * L ^ 13 := Nat.mul_le_mul h3 le_rfl
  have hI' : I ≤ L ^ 16 := by
    rw [hI]
    apply max_le
    · simp only [selectorDegree]; linarith
    · linarith
  -- p * (3 + m) ≤ L^13
  refine ⟨hP, hI', ?_, hm3⟩
  calc p * (3 + m) ≤ L ^ 10 * L ^ 3 := Nat.mul_le_mul hP hm3
    _ = L ^ 13 := by ring

def rows (k N : ℕ) := (side N)^(16+k)
def scalarPrime (k N : ℕ) := fieldSize (2 * rows k N) 0

instance primeFact (k N : ℕ) : Fact (scalarPrime k N).Prime :=
  ⟨(fieldSize_bounds _ _).1⟩

abbrev Scalar (k N : ℕ) := ZMod (scalarPrime k N)

theorem rows_time (k A C : ℕ) :
    ComputableInPolyTime (fun φ => rows k (paddedSize A C φ)) encCNF encUnary :=
  (unary_pow (16+k)).comp (side_time A C)

theorem scalarPrime_time (k A C : ℕ) :
    ComputableInPolyTime (fun φ => scalarPrime k (paddedSize A C φ)) encCNF encUnary :=
  fieldSize_poly (unary_mul' (const 2) (rows_time k A C)) (const 0)

variable {N : ℕ}

theorem scalar_bounds (k : ℕ) (h : 4 ≤ N) :
    side N ≤ scalarPrime k N ∧ 3+dim N+rows k N ≤ scalarPrime k N ∧
    scalarPrime k N ≤ (side N)^(19+k) := by
  have hl := side_large h
  have hm := (degree_bounds _ _ hl (dim_small N)).2.2.2
  have s : (side N)^3 ≤ rows k N := Nat.pow_le_pow_right (by omega) (by omega : 3 ≤ 16+k)
  have ss : side N ≤ (side N)^3 := Nat.le_self_pow (by decide) _
  have lt := (fieldSize_bounds (2 * rows k N) 0).2
  simp only [Nat.zero_add,one_pow,mul_one] at lt
  unfold scalarPrime
  refine ⟨by omega,by omega,?_⟩
  have hi : 8 ≤ (side N)^3 := Nat.pow_le_pow_left hl 3
  calc _ ≤ 8 * rows k N := by omega
       _ ≤ (side N)^3 * rows k N := Nat.mul_le_mul_right _ hi
       _ = _ := by rw [rows,← pow_add,show 3+(16+k)=19+k by omega]

noncomputable def scalarNodes (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N) (size : (encCNF φ).length ≤ N) :
    Nodes (Scalar k N) (Fin (rows k N)) (dim N+1) (proofDegree (side N) (dim N)) (3+dim N)
      (errorDegree (side N) (dim N)) φ :=
  gridNodes φ h size (ZMod.finEquiv _).toEquiv.toEmbedding
    (scalar_bounds k h).1 (scalar_bounds k h).2.1

theorem scalar_tapes (k : ℕ) (h : 4 ≤ N) :
    Fintype.card (Tape (Scalar k N) (dim N+1)) ≤ N^(18*(19+k)) :=
  tape_count h (by rw [ZMod.card]; exact (scalar_bounds k h).2.2)

end General.Compressed.ClauseField
