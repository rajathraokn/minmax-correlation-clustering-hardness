import RowSound

/-! A projection edge either rejects, or returns the decoded value of a row
whose projected symbol agrees with the queried right label. Count occurrences,
including repetitions, in order of symbol, row coin and read. -/
namespace General.Compressed.Decoder
open Finset
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m)

def project (z : ℕ × ℕ) (r s : ℕ) (a b : Cube n) : Option (Cube m) :=
  if D.answer z r s a = b then D.decode z r a else none

abbrev ValidView (m : ℕ) (ok : ℕ → Point → Bool) (i : ℕ) :=
  {y : Cube m // ok i (List.ofFn y) = true}

open scoped Classical in
noncomputable def miss {ok : ℕ → Point → Bool} {i : ℕ} (j : ℕ)
    (S : Finset (ValidView m ok i)) (out : Option (Cube m)) : ℝ :=
  if out = none ∨ ∃ y ∈ S, out = some (T.answer i j y.val) then 0 else 1

def ProjectSound (ok : ℕ → Point → Bool) (L : ℕ) (δ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ q : ℕ → Cube n, ∀ x : ℕ → ℕ → Cube n,
    ∃ S : Finset (ValidView m ok i), S.card ≤ L ∧
      (∑ j ∈ range T.slots, ∑ r ∈ range D.coins, ∑ s ∈ range D.reads,
        miss T j S (D.project (i,j) r s (x r j) (q (D.query (i,j) r s)))) ≤
        δ * ((D.coins * T.slots * D.reads : ℕ) : ℝ)

/-- Extend a `k`-tuple satisfying `P` to an `L`-tuple satisfying `P`, agreeing on the
first `k` coordinates. If `L = 0`, nothing is needed. Otherwise a witness `a` with
`P a` is used as padding. -/
private theorem extend_fin {α : Type*} {L k : ℕ} (hk : k ≤ L) (P : α → Prop) (x : Fin k → α)
    (hx : ∀ i, P (x i)) (h : L = 0 ∨ ∃ a, P a) :
    ∃ y : Fin L → α, (∀ j, P (y j)) ∧ ∀ i, y (Fin.castLE hk i) = x i := by
  rcases h with hL | ⟨a, ha⟩
  · subst hL
    refine ⟨fun j => absurd j.isLt (Nat.not_lt_zero _),
      fun j => absurd j.isLt (Nat.not_lt_zero _), fun i => ?_⟩
    exact absurd (lt_of_lt_of_le i.isLt hk) (Nat.not_lt_zero _)
  · refine ⟨fun j => if hj : j.val < k then x ⟨j.val, hj⟩ else a, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs with hj
      · exact hx _
      · exact ha
    · intro i
      have h1 : (Fin.castLE hk i).val < k := i.isLt
      show (if hj : (Fin.castLE hk i).val < k then x ⟨(Fin.castLE hk i).val, hj⟩ else a)
        = x i
      rw [dite_eq_left h1]
      rfl


theorem rows_of_project {ok : ℕ → Point → Bool} {L : ℕ} {δ : ℝ}
    (h : D.ProjectSound T ok L δ)
    (pad : L = 0 ∨ ∀ i < T.tapes, ∃ y : Cube m, ok i (List.ofFn y) = true) :
    D.RowSound T ok L δ := by
  classical
  intro i hi q x
  obtain ⟨S, hS, hbad⟩ := h i hi q x
  let e := S.equivFin
  obtain ⟨v,hv,he⟩ := extend_fin hS (fun y : Cube m => ok i (List.ofFn y) = true)
    (fun k => (e.symm k).val.val) (fun k => (e.symm k).val.property)
    (pad.imp_right fun hp => hp i hi)
  refine ⟨v, hv, le_trans ?_ hbad⟩
  rw [sum_comm]
  refine sum_le_sum fun j _ => sum_le_sum fun r _ => ?_
  split
  · exact sum_nonneg fun s _ => by unfold miss; split <;> norm_num
  next hmiss =>
    refine sum_le_sum fun s _ => ?_
    unfold project
    split
    · have hnot : ¬ (D.decode (i,j) r (x r j) = none ∨
          ∃ y ∈ S, D.decode (i,j) r (x r j) = some (T.answer i j y.val)) := by
        rintro (hn | ⟨y,hy,hy'⟩)
        · exact hmiss (.inl hn)
        · apply hmiss
          right
          refine ⟨Fin.castLE hS (e ⟨y,hy⟩), ?_⟩
          rw [he, Equiv.symm_apply_apply]
          exact hy'
      simp only [miss, ite_eq_right hnot, le_refl]
    · simp [miss]

end General.Compressed.Decoder
