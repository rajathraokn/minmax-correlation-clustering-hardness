import Decoder

/-! Consistency of a composed view makes one outer proof per inner coin.
Each of the L candidate views then contributes at most the outer error. -/
namespace General.Compressed.Decoder

open Finset
variable {m n L : ℕ} (D : Decoder m n) (T : ViewTest m)

theorem claimed_eq (h : D.Regular T) {v : ℕ → Cube n}
    (hv : D.composed.Accepting D.accept v) {r : ℕ} (hr : r < D.coins)
    {z : ℕ × ℕ} (hz : z ∈ T.positions) :
    D.decode z r (D.piece T v r z) = some (D.claimed v r (T.atPos z)) := by
  obtain ⟨hl,hd,he⟩ := h.onto z hz
  have ha : r * D.locs + T.atPos z < D.coins * D.locs := by
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr))
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left hl _
  have ok := List.all_eq_true.mp (hv _ ha) (D.back z) (List.mem_range.mpr hd)
  have div : (r * D.locs + T.atPos z) / D.locs = r := by
    rw [Nat.mul_comm,Nat.mul_add_div h.locs,Nat.div_eq_of_lt hl,Nat.add_zero]
  have rem : (r * D.locs + T.atPos z) % D.locs = T.atPos z := by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hl]
  simpa only [decide_eq_true_eq,div,rem,he,piece,claimed] using ok

theorem hits_le (p : ℕ → Cube n) (z : ℕ × ℕ) (r : ℕ) (x : Cube n) :
    D.hits p z r x ≤ D.reads := by
  calc
    _ ≤ ∑ _ ∈ range D.reads, (1:ℝ) :=
      sum_le_sum fun _ _ => by split <;> norm_num
    _ = _ := by simp

open scoped Classical in
theorem one_coin (h : D.Regular T) {ok : ℕ → Point → Bool} {Δ : ℝ}
    (outer : T.SoundOnViews ok Δ) (p v : ℕ → Cube n) (hv : D.composed.Accepting D.accept v)
    (V : Fin L → ℕ → Cube m) (valid : ∀ l, T.Accepting ok (V l)) {r : ℕ} (hr : r < D.coins) :
    (∑ z ∈ T.positions, D.hits p z r (D.piece T v r z)) ≤
      (∑ z ∈ T.positions, if Covered T V z (D.decode z r (D.piece T v r z))
        then 0 else D.hits p z r (D.piece T v r z)) +
      L * (Δ * (T.tapes*T.slots : ℕ)) * D.reads := by
  let matchAt := fun (l : Fin L) z =>
    if T.proposed (V l) z = D.claimed v r (T.atPos z) then (1:ℝ) else 0
  have one (l : Fin L) : ∑ z ∈ T.positions, matchAt l z ≤ Δ * (T.tapes*T.slots : ℕ) := by
    rw [show (∑ z ∈ T.positions, matchAt l z) = T.score (D.claimed v r) (V l) from
      (T.score_eq _ _).symm]
    exact outer _ _ (valid l)
  have count : (∑ z ∈ T.positions, (∑ l, matchAt l z) * D.reads) ≤
      L * (Δ * (T.tapes*T.slots : ℕ)) * D.reads := by
    rw [← sum_mul,sum_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    simpa using sum_le_sum (s := univ) (fun l _ => one l)
  refine le_trans ?_ (add_le_add_right count _)
  rw [← sum_add_distrib]
  refine sum_le_sum fun z hz => ?_
  have nn (l : Fin L) (_ : l ∈ univ) : 0 ≤ matchAt l z := by unfold matchAt; split <;> norm_num
  split
  · rename_i listed
    rcases listed with impossible | ⟨l,hl⟩
    · rw [D.claimed_eq T h hv hr hz] at impossible
      contradiction
    rw [D.claimed_eq T h hv hr hz] at hl
    have le := single_le_sum nn (mem_univ l)
    rw [show matchAt l z = 1 by simp [matchAt,(Option.some.inj hl).symm]] at le
    rw [zero_add]
    exact (D.hits_le _ _ _ _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) le)
  · exact le_add_of_nonneg_right (mul_nonneg (sum_nonneg nn) (Nat.cast_nonneg _))

end General.Compressed.Decoder
