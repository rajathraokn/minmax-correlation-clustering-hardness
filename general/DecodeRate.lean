import DecodeSound
import PlaneSound

/-! The same field and the same geometric theorem suffice for block
requests. Accommodate up to L⁵ bits in addition to the clause nodes. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL LineTest Finset Layout

theorem node_space {N w : ℕ} (h : 4 ≤ N) (hw : w ≤ (side N)^5) (k : ℕ) :
    3+dim N+w+rows k N ≤ scalarPrime k N ∧
    proofDegree (side N) (dim N) * Fintype.card (Read (dim N) ⊕ Fin w) ≤ (side N)^16 := by
  have hl := side_large h
  have pos : 0 < side N := by omega
  have hd := degree_bounds _ _ hl (dim_small N)
  have size : 3+dim N+w ≤ (side N)^6 := by
    have := hd.2.2.2.trans (Nat.pow_le_pow_right pos (by decide : 3 ≤ 5))
    rw [show (6:ℕ) = 5+1 by decide,pow_succ]
    have := Nat.mul_le_mul_left ((side N)^5) hl
    omega
  constructor
  · have le := size.trans (show (side N)^6 ≤ rows k N from
      Nat.pow_le_pow_right pos (by omega : 6 ≤ 16+k))
    have lt := (fieldSize_bounds (2 * rows k N) 0).2
    simp only [Nat.zero_add,one_pow,mul_one] at lt
    unfold scalarPrime
    omega
  · simp only [Read,Fintype.card_sum,Fintype.card_fin]
    exact (Nat.mul_le_mul hd.1 size).trans_eq (pow_add _ 10 6).symm

variable {N a w : ℕ} {φ : CNF ℕ} (L : Layout φ (side N) (dim N))
    (e : Fin (side N) ↪ Scalar (5+a*2) N) (t : Tags (dim N) ↪ Scalar (5+a*2) N)
    (u : Read (dim N) ⊕ Fin w ↪ Scalar (5+a*2) N)
    (r : Fin (rows (5+a*2) N) ↪ Scalar (5+a*2) N) (disj : ∀ s j, r s ≠ u j)

theorem scalar_decoder (h : 4 ≤ N) (ha : 128 ≤ a) (hw : w ≤ (side N)^5)
    (width : ∀ c ∈ φ, c.length ≤ 3) (f : Vec (Scalar (5+a*2) N) (dim N+1) → Scalar (5+a*2) N) :
    ∃ B : Finset (Solution φ), B.card ≤ (side N)^(1+a*2) ∧
      ∀ (req : Fin w → ℕ) (p : Tape (Scalar (5+a*2) N) (dim N+1) →
        Scalar (5+a*2) N → Scalar (5+a*2) N → Scalar (5+a*2) N),
        mass (fun v => Misses (outputBits req) B (L.decodeBits e t u r disj req v (p v)))
          (L.decoderNodes e t u r disj req).position (fun v s => p v (r s)) f ≤
        1 / (side N : ℝ) * Fintype.card (Tape (Scalar (5+a*2) N) (dim N+1)) *
          rows (5+a*2) N * scalarPrime (5+a*2) N := by
  let k := 5+a*2
  let F := Scalar k N
  let ε := 1 / (side N : ℝ)
  let τ := 1 / (side N : ℝ)^a
  have hl := side_large h
  have hl' : (2 : ℝ) ≤ side N := by exact_mod_cast hl
  have pos : (0 : ℝ) < side N := by linarith
  have ht : 0 < τ := by unfold τ; positivity
  have he : 0 < ε := by unfold ε; positivity
  have t1 : τ ≤ 1 := (div_le_iff₀ (by positivity : 0 < (side N : ℝ)^a)).mpr
    (by rw [one_mul]; exact one_le_pow₀ (by linarith))
  have e1 : ε ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have budget : 12 ≤ ε * τ^2 * (side N : ℝ)^k :=
    reserve a 1 h he (by rw [pow_one]; exact (div_mul_cancel₀ _ pos.ne').symm.le)
      (div_mul_cancel₀ _ (pow_pos pos a).ne').symm.le
  have hd := degree_bounds _ _ hl (dim_small N)
  have row : proofDegree (side N) (dim N)+1 ≤ (side N)^16 :=
    hd.1.trans_lt (Nat.pow_lt_pow_right hl (by decide : 10 < 16))
  have q : rows k N ≤ Fintype.card (Scalar k N) := by
    rw [ZMod.card]
    have := (scalar_bounds k h).2.1
    omega
  have : Nonempty (Fin (rows (5+a*2) N)) := ⟨⟨0,pow_pos (by omega : 0 < side N) _⟩⟩
  have small := scalar_rate he budget row q
  have dt := scalar_rate he budget ((Nat.le_succ _).trans row) q
  have sq : τ^2 ≤ τ := by nlinarith
  have lt : ε*τ^2 ≤ τ^2 := mul_le_of_le_one_left (by positivity) e1
  have test : Geometric F (dim N+1) (proofDegree (side N) (dim N)) τ (ε/4) :=
    scalar_sound h ha
  have err : ε/4 * Fintype.card (LineTest.Seeds F (dim N+1)) * Fintype.card F +
        Fintype.card (Vec F (dim N+1)) * (Fintype.card F : ℝ) ≤
      ε/2 * Fintype.card (LineTest.Seeds F (dim N+1)) * Fintype.card F := by
    have one : (1 : ℝ) ≤ ε/4 * Fintype.card F := by
      have le : ε*τ^2/12 ≤ ε/4 := by nlinarith [mul_le_of_le_one_right he.le (sq.trans t1)]
      have bound := small.trans (mul_le_mul_of_nonneg_right le (by positivity))
      push_cast at bound
      change _ ≤ ε/4 * Fintype.card F at bound
      linarith
    have card : Fintype.card F ≤ Fintype.card (Vec F (dim N+1)) :=
      Fintype.card_le_of_injective (fun a _ => a) (fun _ _ h => congrFun h 0)
    have one' := one.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr card) (by positivity))
    simp only [LineTest.Seeds,Fintype.card_prod,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right one'
      (show 0 ≤ (Fintype.card (Vec F (dim N+1)) : ℝ) * Fintype.card F by positivity)]
  obtain ⟨B,hB,ok⟩ := L.decoder_sound e t u r disj width ht
    (weak_of_geometric (by positivity) test)
    (dt.trans (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg τ]) (by positivity)))
    (small.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))
    ((div_le_iff₀ (by positivity)).mpr dt)
    ((div_le_iff₀ (by positivity)).mpr (scalar_rate he budget (node_space h hw k).2 (by simp [k])))
    ((div_le_iff₀ (by positivity)).mpr (scalar_rate he budget hd.2.1 q)) err f
  refine ⟨B,?_,by simpa only [Fintype.card_fin,ZMod.card] using ok⟩
  rw [show τ = 1 / (side N : ℝ)^a from rfl,div_pow,one_pow,← mul_div_assoc,mul_one] at hB
  have bound := (div_le_iff₀ (by positivity)).mp hB
  rw [pow_add,pow_one,pow_mul]
  exact_mod_cast bound.trans (mul_le_mul_of_nonneg_right hl' (by positivity))

end General.Compressed.ClauseField
