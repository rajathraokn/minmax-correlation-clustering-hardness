import Inner

/-! Restricting a decoder to short inputs and short outputs.
Every restricted decode either rejects or agrees with the original decode,
so tape soundness is inherited with the same list. -/
namespace General.Compressed
namespace Decoder
open Finset

variable {m n : ℕ}

/-- Only accept short inputs, and only output short symbols. -/
noncomputable def restrict (D : Decoder m n) (s b : ℕ) : Decoder m n :=
  open Classical in
  { D with decode := fun z r x =>
      if Short b x then (D.decode z r x).filter (fun a => decide (Short s a)) else none }

/-- A restricted decode rejects or agrees with the original decode. -/
theorem restrict_decode (D : Decoder m n) (s b : ℕ) (z : ℕ × ℕ) (r : ℕ) (x : Cube n) :
    (D.restrict s b).decode z r x = none ∨
      (D.restrict s b).decode z r x = D.decode z r x := by
  classical
  unfold restrict
  dsimp only
  split_ifs with hb
  · cases hd : D.decode z r x with
    | none => left; rfl
    | some a =>
      simp only [Option.filter]
      split_ifs <;> simp
  · left; rfl

/-- Successful restricted decodes have short symbols and short inputs. -/
theorem restrict_short (D : Decoder m n) (s b : ℕ) {z : ℕ × ℕ} {r : ℕ} {x : Cube n}
    {a : Cube m} (h : (D.restrict s b).decode z r x = some a) :
    Short s a ∧ Short b x := by
  classical
  unfold restrict at h
  dsimp only at h
  split_ifs at h with hb
  cases hd : D.decode z r x with
  | none => rw [hd] at h; exact absurd h (by simp [Option.filter])
  | some c =>
    rw [hd] at h
    simp only [Option.filter] at h
    split_ifs at h with hc
    · cases h
      exact ⟨of_decide_eq_true hc, hb⟩

theorem restrict_decode_some (D : Decoder m n) (s b : ℕ) {z : ℕ × ℕ} {r : ℕ} {x : Cube n}
    {a : Cube m} (hb : Short b x) (hs : Short s a) (h : D.decode z r x = some a) :
    (D.restrict s b).decode z r x = some a := by
  classical
  unfold restrict
  dsimp only
  rw [ite_eq_left hb, h]
  simp only [Option.filter]
  rw [ite_eq_left (decide_eq_true hs)]

theorem tapeSound_mono (D : Decoder m n) (T : ViewTest m) {ok : ℕ → Point → Bool}
    {L : ℕ} {δ ε : ℝ} (h : D.TapeSound T ok L δ) (le : δ ≤ ε) :
    D.TapeSound T ok L ε := by
  classical
  unfold TapeSound at h ⊢
  intro i hi q
  obtain ⟨y, hy, hx⟩ := h i hi q
  refine ⟨y, hy, fun x => (hx x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)

theorem restrict_sound (D : Decoder m n) (T : ViewTest m) (s b : ℕ)
    {ok : ℕ → Point → Bool} {L : ℕ} {δ : ℝ}
    (h : D.TapeSound T ok L δ) : (D.restrict s b).TapeSound T ok L δ := by
  classical
  unfold TapeSound at h ⊢
  intro i hi q
  obtain ⟨y, hy, hx⟩ := h i hi q
  refine ⟨y, hy, fun x => le_trans ?_ (hx x)⟩
  have e1 : (D.restrict s b).coins = D.coins := rfl
  have e2 : (D.restrict s b).reads = D.reads := rfl
  have e3 : (D.restrict s b).answer = D.answer := rfl
  have e4 : (D.restrict s b).query = D.query := rfl
  rw [e1, e2, e3, e4]
  refine sum_le_sum fun r _ => sum_le_sum fun j _ => ?_
  have nonneg : (0:ℝ) ≤ ∑ t ∈ range D.reads,
      if D.answer (i,j) r t (x r j) = q (D.query (i,j) r t) then (1:ℝ) else 0 :=
    sum_nonneg fun t _ => by split_ifs <;> norm_num
  rcases D.restrict_decode s b (i,j) r (x r j) with hn | he
  · rw [ite_eq_left (Or.inl hn)]
    split_ifs
    · exact le_refl _
    · exact nonneg
  · rw [he]

theorem rows_mono (D : Decoder m n) (T : ViewTest m) {ok : ℕ → Point → Bool}
    {L : ℕ} {δ ε : ℝ} (h : D.RowSound T ok L δ) (le : δ ≤ ε) :
    D.RowSound T ok L ε := by
  classical
  unfold RowSound at h ⊢
  intro i hi q x
  obtain ⟨y, hy, hx⟩ := h i hi q x
  refine ⟨y, hy, hx.trans ?_⟩
  exact mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _)

theorem restrict_rows (D : Decoder m n) (T : ViewTest m) (s b : ℕ)
    {ok : ℕ → Point → Bool} {L : ℕ} {δ : ℝ}
    (h : D.RowSound T ok L δ) : (D.restrict s b).RowSound T ok L δ := by
  classical
  unfold RowSound at h ⊢
  intro i hi q x
  obtain ⟨y, hy, hx⟩ := h i hi q x
  refine ⟨y, hy, le_trans ?_ hx⟩
  have e1 : (D.restrict s b).coins = D.coins := rfl
  have e2 : (D.restrict s b).reads = D.reads := rfl
  have e3 : (D.restrict s b).answer = D.answer := rfl
  have e4 : (D.restrict s b).query = D.query := rfl
  rw [e1, e2, e3, e4]
  refine sum_le_sum fun r _ => sum_le_sum fun j _ => ?_
  have nonneg : (0:ℝ) ≤ ∑ t ∈ range D.reads,
      if D.answer (i,j) r t (x r j) = q (D.query (i,j) r t) then (1:ℝ) else 0 :=
    sum_nonneg fun t _ => by split_ifs <;> norm_num
  rcases D.restrict_decode s b (i,j) r (x r j) with hn | he
  · rw [ite_eq_left (Or.inl hn)]
    split_ifs
    · exact le_refl _
    · exact nonneg
  · rw [he]

/-- `Encodes`, where each witness inner proof is additionally `b`-short. -/
def EncodesShort (D : Decoder m n) (T : ViewTest m) (ok : ℕ → Point → Bool) (b : ℕ) :
    Prop :=
  ∀ i < T.tapes, ∀ y : Cube m, ok i (List.ofFn y) = true →
    ∃ p : ℕ → Cube n, ∀ j < T.slots, ∀ r < D.coins, ∃ x : Cube n,
      Short b x ∧ D.decode (i,j) r x = some (T.answer i j y) ∧
      ∀ s < D.reads, D.answer (i,j) r s x = p (D.query (i,j) r s)

theorem encodes_of_encodesShort (D : Decoder m n) (T : ViewTest m)
    {ok : ℕ → Point → Bool} {b : ℕ} (h : D.EncodesShort T ok b) : D.Encodes T ok := by
  intro i hi y hy
  obtain ⟨p, hp⟩ := h i hi y hy
  refine ⟨p, fun j hj r hr => ?_⟩
  obtain ⟨x, _, hd, ha⟩ := hp j hj r hr
  exact ⟨x, hd, ha⟩

theorem restrict_encodes (D : Decoder m n) (T : ViewTest m) (s b : ℕ)
    {ok : ℕ → Point → Bool}
    (short : ∀ i j (y : Cube m), Short s (T.answer i j y))
    (h : D.EncodesShort T ok b) : (D.restrict s b).Encodes T ok := by
  intro i hi y hy
  obtain ⟨p, hp⟩ := h i hi y hy
  refine ⟨p, fun j hj r hr => ?_⟩
  obtain ⟨x, hb, hd, ha⟩ := hp j hj r hr
  exact ⟨x, D.restrict_decode_some s b hb (short i j y) hd, ha⟩

end Decoder
end General.Compressed
