import ShortSlice
import AlphabetRun

/-! Write each field element directly in binary in the low coordinates of the cube.
When the cube is too narrow for the field, the identity code is used. -/
namespace General.Compressed

def fieldBits {m : ℕ} (p : ℕ) (x : Cube m) (t : ℕ) : Cube m :=
  if Nat.log 2 p + 1 ≤ m then fun i => (fingerprint p x t).testBit i.val else x

theorem lt_two_pow_log_succ {p n : ℕ} (hn : n < p) (k : ℕ) (hk : Nat.log 2 p + 1 ≤ k) :
    n < 2 ^ k :=
  hn.trans ((Nat.lt_pow_succ_log_self (by norm_num) p).trans_le
    (Nat.pow_le_pow_right (by norm_num) hk))

theorem fieldBits_short {m p : ℕ} (hp : 0 < p) (x : Cube m) (t : ℕ) :
    Short (Nat.log 2 p + 1) (fieldBits p x t) := by
  intro i hi
  by_cases h : Nat.log 2 p + 1 ≤ m
  · simp only [fieldBits, h, ↓reduceIte]
    exact Nat.testBit_eq_false_of_lt
      (lt_two_pow_log_succ (residue_lt hp t (List.ofFn x)) _ hi)
  · exact absurd (hi.trans i.isLt.le) h

theorem fieldBits_eq {m p : ℕ} (hp : 0 < p) (h : Nat.log 2 p + 1 ≤ m) {x y : Cube m}
    {t : ℕ} (he : fieldBits p x t = fieldBits p y t) :
    fingerprint p x t = fingerprint p y t := by
  simp only [fieldBits, h, ↓reduceIte] at he
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · exact congrFun he ⟨i, hi⟩
  · have hm : m ≤ i := Nat.le_of_not_lt hi
    have hx : fingerprint p x t < p := residue_lt hp t (List.ofFn x)
    have hy : fingerprint p y t < p := residue_lt hp t (List.ofFn y)
    rw [Nat.testBit_eq_false_of_lt (lt_two_pow_log_succ hx _ (h.trans hm)),
      Nat.testBit_eq_false_of_lt (lt_two_pow_log_succ hy _ (h.trans hm))]

theorem fieldBits_separated' {m p k : ℕ} {η : ℝ} (hp : 0 < p)
    (sep : Separated k (@fingerprint m p) η) : Separated k (@fieldBits m p) η := by
  intro a b hab
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (sep a b hab)
  intro t ht
  obtain ⟨mem, he⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨mem, ?_⟩
  by_cases h : Nat.log 2 p + 1 ≤ m
  · exact fieldBits_eq hp h he
  · exact (hab (by simpa [fieldBits, h] using he)).elim

theorem fieldBits_separated (m r : ℕ) :
    Separated (fieldSize m r) (@fieldBits m (fieldSize m r)) (1 / ((r : ℝ)+1)) :=
  fieldBits_separated' (fieldSize_bounds m r).1.pos
    (fingerprint_separated (fieldSize_bounds m r).1 (fieldSize_distance m r))

theorem fieldBits_alphabet' {m p : ℕ} (hp : 0 < p) :
    ∃ S : Finset (Cube m), S.card ≤ p ∧ ∀ x t, fieldBits p x t ∈ S := by
  by_cases h : Nat.log 2 p + 1 ≤ m
  · refine ⟨(Finset.range p).image (fun n => fun i : Fin m => n.testBit i.val),
      Finset.card_image_le.trans (Finset.card_range p).le, ?_⟩
    intro x t
    simp only [fieldBits, h, ↓reduceIte]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (residue_lt hp t (List.ofFn x)))
  · refine ⟨Finset.univ, ?_, fun x t => Finset.mem_univ _⟩
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (Nat.pow_log_le_self 2 hp.ne')

theorem fieldBits_alphabet (m r : ℕ) :
    ∃ S : Finset (Cube m), S.card ≤ 2*((m+1)*(r+1)^2) ∧
      ∀ x t, fieldBits (fieldSize m r) x t ∈ S := by
  obtain ⟨S, le, mem⟩ := fieldBits_alphabet' (m := m) (fieldSize_bounds m r).1.pos
  exact ⟨S, le.trans (fieldSize_bounds m r).2.2, mem⟩

end General.Compressed

