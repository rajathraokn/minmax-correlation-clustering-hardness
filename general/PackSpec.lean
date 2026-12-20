import ShortSlice

namespace General.Compressed

lemma getD_ofFn_lt {n : ℕ} (x : Cube n) (j : ℕ) (hj : j < n) :
    (List.ofFn x).getD j false = x ⟨j, hj⟩ := by
  simp [List.getD_eq_getElem?_getD, hj]

/-- The packed word: the guess in the first `s` positions, then block `d` at
offset `s + d*b`, using total access via `getD`. -/
def packWord {m n : ℕ} (s b : ℕ) (a : Cube m) (f : ℕ → Cube n) : Cube n :=
  fun i => if i.val < s then (List.ofFn a).getD i.val false
    else (List.ofFn (f ((i.val - s) / b))).getD ((i.val - s) % b) false

theorem short_pack {m n s b k : ℕ} (h : s+k*b ≤ n) (a : Cube m) (f : ℕ → Cube n)
    (ha : Short s a) (hf : ∀ d < k, Short b (f d)) :
    ∃ x : Cube n, shortSlice m 0 s (List.ofFn x) = a ∧
      ∀ d < k, shortSlice n (s+d*b) b (List.ofFn x) = f d := by
  refine ⟨packWord s b a f, ?_, ?_⟩
  · funext i
    unfold shortSlice
    by_cases hi : i.val < s
    · have hin : 0 + i.val < n := by omega
      rw [ite_eq_left hi, getD_ofFn_lt _ _ hin]
      simp only [packWord, Nat.zero_add, ite_eq_left hi]
      exact getD_ofFn_lt a i.val i.isLt
    · rw [ite_eq_right hi]
      exact (ha i (by omega)).symm
  · intro d hd
    funext i
    unfold shortSlice
    by_cases hi : i.val < b
    · have hle : (d+1)*b ≤ k*b := Nat.mul_le_mul_right b (by omega)
      have hin : s + d*b + i.val < n := by
        rw [Nat.succ_mul] at hle; omega
      rw [ite_eq_left hi, getD_ofFn_lt _ _ hin]
      have hns : ¬ (s + d*b + i.val < s) := by omega
      have hsub : s + d*b + i.val - s = i.val + b*d := by
        rw [Nat.mul_comm]; omega
      have hb : 0 < b := by omega
      have hdiv : (i.val + b*d) / b = d := by
        rw [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hi, Nat.zero_add]
      have hmod : (i.val + b*d) % b = i.val := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
      simp only [packWord, ite_eq_right hns, hsub, hdiv, hmod]
      exact getD_ofFn_lt (f d) i.val i.isLt
    · rw [ite_eq_right hi]
      exact (hf d hd i (by omega)).symm

theorem Decoder.short_packs {m n : ℕ} (D : Decoder m n) (s b : ℕ)
    (size : s + D.degree*b ≤ n)
    (guess : D.guess = shortSlice m 0 s)
    (block : D.block = fun w d => shortSlice n (s+d*b) b w)
    (pos : 0 < D.degree)
    (small : ∀ i < D.locs, ∀ r < D.coins, ∀ d < D.degree, ∀ x a,
      D.decode (D.route i d) r x = some a → Short s a ∧ Short b x) :
    D.Packs := by
  intro i hi r hr a f hdec
  have ha : Short s a := (small i hi r hr 0 pos (f 0) a (hdec 0 pos)).1
  have hf : ∀ d < D.degree, Short b (f d) :=
    fun d hd => (small i hi r hr d hd (f d) a (hdec d hd)).2
  obtain ⟨x, hx1, hx2⟩ := short_pack size a f ha hf
  refine ⟨x, ?_, ?_⟩
  · rw [guess]; exact hx1
  · intro d hd
    rw [block]
    exact hx2 d hd

end General.Compressed

