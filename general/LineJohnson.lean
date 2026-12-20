import LinePatch

/-! A weak Johnson bound. Retaining the exact diagonal contribution
costs one power of the threshold less than the coarser heavy list bound. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}

theorem low_roots {a b : F → F} (ha : Low d a) (hb : Low d b) (hne : a ≠ b) :
    (univ.filter fun z => a z = b z).card ≤ d := by
  obtain ⟨P,hP,h⟩ := ha.sub hb
  change ∀ z, P.eval z = a z - b z at h
  have ne : P ≠ 0 := by
    intro he
    apply hne
    funext z
    exact sub_eq_zero.mp (by rw [← h z,he,Polynomial.eval_zero])
  exact (root_count id Function.injective_id P ne (fun z => a z = b z)
    (fun z hz => by rw [id,h,hz,sub_self])).trans hP

omit [Field F] in
theorem sharp_list (C : Finset (F → F)) (f : F → F) {t : ℝ} (ht : 0 < t)
    (he : ∀ a ∈ C, t * Fintype.card F ≤ score f a)
    (sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → score a b ≤ t^2 * Fintype.card F / 2)
    [Nonempty F] : (C.card : ℝ) * t ≤ 2 := by
  let c (x : F) := ∑ a ∈ C, hit (f x) (a x)
  let N := (Fintype.card F : ℝ)
  let L := (C.card : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hl : 0 ≤ L := Nat.cast_nonneg _
  have low : L * (t*N) ≤ ∑ x, c x := by
    unfold c
    rw [sum_comm]
    simpa only [sum_const,nsmul_eq_mul,score,L,N] using sum_le_sum he
  have high : ∑ x, c x ^ 2 ≤ ∑ x, c x + L * (L * (t^2 * N / 2)) := by
    have row : ∀ a ∈ C, ∑ b ∈ C, ∑ x, hit (f x) (a x) * hit (f x) (b x) ≤
        score f a + L * (t^2*N/2) := by
      intro a ha
      rw [← add_sum_erase C _ ha]
      apply add_le_add
      · exact sum_le_sum fun x _ => by unfold hit; split <;> simp
      calc _ ≤ ∑ _b ∈ C.erase a, t^2*N/2 := by
             refine sum_le_sum fun b hb => le_trans ?_
               (sep a ha b (mem_of_mem_erase hb) (ne_of_mem_erase hb).symm)
             refine sum_le_sum fun x _ => ?_
             unfold hit
             split_ifs <;> grind
           _ ≤ _ := by
             rw [sum_const,nsmul_eq_mul]
             exact mul_le_mul_of_nonneg_right
               (Nat.cast_le.mpr (card_le_card (erase_subset _ _))) (by positivity)
    have h := sum_le_sum row
    rw [sum_add_distrib,sum_const,nsmul_eq_mul] at h
    unfold c
    rw [sum_comm (s := univ) (t := C)]
    refine le_trans (le_of_eq ?_) h
    simp_rw [sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  have cs : (∑ x, c x)^2 ≤ N * ∑ x, c x^2 := by
    simpa only [card_univ] using sq_sum_le_card_mul_sum_sq (s := univ) (f := c)
  have a := cs.trans (mul_le_mul_of_nonneg_left high hn.le)
  have b := pow_le_pow_left₀ (show 0 ≤ L * (t*N) by positivity) low 2
  have key : (∑ x, c x)^2 ≤ 2*N*(∑ x, c x) := by linarith only [a,b]
  have total : (∑ x, c x) ≤ 2*N := by
    by_contra! h
    have pos := mul_lt_mul_of_pos_right h (lt_trans (by positivity) h)
    rw [← sq] at pos
    exact key.not_gt pos
  exact le_of_mul_le_mul_right (by rw [mul_assoc]; exact low.trans total) hn

/- Count both orientations of every collision. -/
omit [Field F] in
theorem ambiguous (C : Finset (F → F))
    (sep : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (univ.filter fun z => a z = b z).card ≤ d) :
    2 * (univ.filter fun z => ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a z = b z).card ≤
      C.card * C.card * d := by
  classical
  let P := (C ×ˢ C).filter fun p => p.1 ≠ p.2
  let A := univ.filter fun z => ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a z = b z
  let R (p : (F → F) × (F → F)) (z : F) := p.1 z = p.2 z
  calc 2*A.card = ∑ _z ∈ A, 2 := by simp [Nat.mul_comm]
       _ ≤ ∑ z ∈ A, (P.filter fun p => R p z).card := by
         refine sum_le_sum fun z hz => ?_
         obtain ⟨a,ha,b,hb,ab,eq⟩ := (mem_filter.mp hz).2
         exact one_lt_card.mpr ⟨(a,b),by simp [P,R,ha,hb,ab,eq],
           (b,a),by simp [P,R,ha,hb,Ne.symm ab,eq],by simp [ab]⟩
       _ = ∑ p ∈ P, (A.filter (R p)).card := by
         simp only [card_filter]
         exact sum_comm
       _ ≤ ∑ _p ∈ P, d := by
         refine sum_le_sum fun p hp => ?_
         obtain ⟨hp,ne⟩ := mem_filter.mp hp
         exact (card_le_card (filter_subset_filter _ (subset_univ A))).trans
           (sep p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2 ne)
       _ ≤ _ := by
         rw [sum_const,smul_eq_mul]
         exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_product _ _))

theorem weak_johnson (C : Finset (F → F)) (f : F → F) {t : ℝ} (ht : 0 < t)
    (rate : (d : ℝ) ≤ t^2 * Fintype.card F / 2)
    (deg : ∀ a ∈ C, Low d a)
    (matchRate : ∀ a ∈ C, t * Fintype.card F ≤ score f a) :
    (C.card : ℝ) * t ≤ 2 ∧
    ((univ.filter fun z => ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ a z = b z).card : ℝ) * t^2 ≤
      2 * d := by
  have sep := fun a ha b hb ne => low_roots (deg a ha) (deg b hb) ne
  have h := sharp_list C f ht matchRate (by
    intro a ha b hb ne
    simp only [score,hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact (Nat.cast_le.mpr (sep a ha b hb ne)).trans rate)
  refine ⟨h,?_⟩
  have k := Nat.cast_le (α := ℝ) |>.mpr (ambiguous C sep)
  push_cast at k
  have sq := pow_le_pow_left₀ (by positivity) h 2
  linarith only [mul_le_mul_of_nonneg_right k (sq_nonneg t),
    mul_le_mul_of_nonneg_right sq (Nat.cast_nonneg (α := ℝ) d)]

end General.Compressed.LineTest
