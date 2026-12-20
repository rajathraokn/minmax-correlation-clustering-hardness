import Tree

/-! Explicit deletion tests. Positions are split into consecutive blocks of
size floor(length / (b+1)), with any leftover positions retained. -/
namespace General.Compressed

variable {α : Type} [DecidableEq α] {b m : ℕ}

def child (X : List α) (i : Fin (b+1)) : List α :=
  let q := X.length / (b+1)
  X.take (i.val*q) ++ X.drop ((i.val+1)*q)

def test (b : ℕ) (X : List α) : Deletion α b :=
  (X.toFinset, fun i => (child X i).toFinset)

def runDepth (b : ℕ) : ℕ → List α → List (Deletion α b)
  | 0, _ => []
  | d+1, X =>
    if X.length ≤ b then []
    else test b X :: (List.finRange (b+1)).flatMap (fun i => runDepth b d (child X i))

/-- Enumerate tests, with no arbitrary choice of a partition or a list order. -/
def treeRun (b m : ℕ) (X : List α) : List (Deletion α b) := runDepth b (2*(b+1)*m) X

omit [DecidableEq α] in
theorem child_sub (X : List α) (i : Fin (b+1)) : (child X i).Sublist X := by
  let q := X.length / (b+1)
  have h := List.drop_sublist_drop_left X (Nat.mul_le_mul_right q (Nat.le_succ i.val))
  exact (h.append_left (X.take (i.val*q))).trans (by rw [List.take_append_drop])

omit [DecidableEq α] in
private theorem child_size (X : List α) (i : Fin (b+1)) :
    (child X i).length = X.length - X.length / (b+1) := by
  let q := X.length / (b+1)
  have h : (i.val+1)*q ≤ X.length :=
    (Nat.mul_le_mul_right q i.isLt).trans (Nat.mul_div_le ..)
  rw [Nat.succ_mul] at h
  change (X.take (i.val*q) ++ X.drop ((i.val+1)*q)).length = X.length - q
  rw [List.length_append, List.length_take, List.length_drop, Nat.succ_mul]
  rw [min_eq_left ((Nat.le_add_right _ _).trans h)]
  have eq : q + (i.val*q + (X.length - (i.val*q + q))) = q + (X.length - q) := by
    rw [← Nat.add_assoc, Nat.add_comm q, Nat.add_sub_of_le h,
      Nat.add_sub_of_le ((Nat.le_add_left _ _).trans h)]
  exact Nat.add_left_cancel eq

private theorem strong_test (b : ℕ) (X : List α) : Strong (test b X) := by
  intro i j hij a
  simp only [test, List.mem_toFinset]
  intro hi
  refine ⟨fun h => (child_sub X j).subset h, ?_⟩
  intro hx
  have hn : a ∉ child X i := fun ha => hi ⟨fun _ => hx,fun _ => ha⟩
  let q := X.length / (b+1)
  have splitAt (r : ℕ) : a ∈ X.take r ∨ a ∈ X.drop r :=
    List.mem_append.mp (by rw [List.take_append_drop]; exact hx)
  apply List.mem_append.mpr
  rcases Nat.lt_or_gt_of_ne (fun he => hij (Fin.ext he)) with h|h
  · have ha := (splitAt ((i.val+1)*q)).resolve_right
      (fun h => hn (List.mem_append.mpr (.inr h)))
    exact .inl (List.take_subset_take_left X (Nat.mul_le_mul_right q h) ha)
  · have ha := (splitAt (i.val*q)).resolve_left
      (fun h => hn (List.mem_append.mpr (.inl h)))
    exact .inr (List.drop_subset_drop_left X (Nat.mul_le_mul_right q h) ha)

private def Good (b d : ℕ) (X : List α) : Prop :=
  (runDepth b d X).length + 1 ≤ (b+1)^d ∧
  (∀ t ∈ runDepth b d X, Strong t) ∧
  ∀ active : Finset α → Prop, (∀ t ∈ runDepth b d X, active t.1 → ∃ i, active (t.2 i)) →
      active X.toFinset → ∃ Y, Y ⊆ X.toFinset ∧ Y.card ≤ b ∧ active Y

private theorem done_small (d : ℕ) {X : List α} (small : X.length ≤ b) : Good b d X := by
  have empty : runDepth b d X = [] := by cases d <;> simp [runDepth,small]
  unfold Good
  rw [empty]
  exact ⟨Nat.one_le_pow _ _ (by omega),by simp,
    fun _ _ h => ⟨X.toFinset, Finset.Subset.refl _, (List.toFinset_card_le X).trans small,h⟩⟩

private theorem combine {d : ℕ} (hb : 1 ≤ b) (X : List α) (big : b < X.length)
    (ih : ∀ i : Fin (b+1), Good b d (child X i)) : Good b (d+1) X := by
  let sub (i : Fin (b+1)) := runDepth b d (child X i)
  unfold Good
  rw [runDepth,ite_eq_right big.not_ge]
  refine ⟨?_,?_,?_⟩
  · have bound (l : List (Fin (b+1))) :
        (l.flatMap sub).length + l.length ≤ l.length * (b+1)^d := by
      induction l with
      | nil => simp
      | cons i l hl =>
        rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
        have h : (sub i).length + 1 ≤ (b+1)^d := (ih i).1
        omega
    have hs := bound (List.finRange (b+1))
    rw [List.length_finRange] at hs
    change ((List.finRange (b+1)).flatMap sub).length + 1 + 1 ≤ _
    rw [Nat.pow_succ,Nat.mul_comm]
    omega
  · intro t ht
    rcases List.mem_cons.mp ht with rfl|hs
    · exact strong_test b X
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hs
    exact (ih i).2.1 t hi
  intro active step hx
  obtain ⟨i,hi⟩ := step (test b X) (List.mem_cons.mpr (.inl rfl)) hx
  obtain ⟨Y,hY,sz,act⟩ := (ih i).2.2 active (fun t ht =>
    step t (List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,ht⟩)))) hi
  exact ⟨Y,hY.trans (fun _ ha => List.mem_toFinset.mpr
    ((child_sub X i).subset (List.mem_toFinset.mp ha))),sz,act⟩

private theorem grow (hb : 1 ≤ b) (m : ℕ) :
    ∀ d, 2*(b+1)*m ≤ d → ∀ X : List α, X.Nodup → X.length ≤ 2^m → Good b d X := by
  induction m with
  | zero =>
    intro d _ X _ sz
    exact done_small d (sz.trans hb)
  | succ m ih =>
    let n := 2^m
    let q := max 1 (n / (b+1))
    have span : n ≤ 2*(b+1)*q := by
      have h₁ := Nat.mul_le_mul_left (b+1) (show n/(b+1) ≤ q from le_max_right ..)
      have h₂ := Nat.le_mul_of_pos_right (b+1) (show 1 ≤ q from le_max_left ..)
      have h₃ := Nat.div_add_mod n (b+1)
      have h₄ : n % (b+1) < b+1 := Nat.mod_lt n (Nat.succ_pos b)
      rw [Nat.mul_assoc]
      omega
    have levels (r : ℕ) : ∀ d, 2*(b+1)*m + r ≤ d →
        ∀ X : List α, X.Nodup → X.length ≤ n+r*q → Good b d X := by
      induction r with
      | zero => simpa [n] using ih
      | succ r step =>
        intro d hd X nd sz
        by_cases small : X.length ≤ b
        · exact done_small d small
        by_cases done : X.length ≤ n
        · exact ih d (by omega) X nd done
        have hq : q ≤ X.length / (b+1) := max_le
          (Nat.div_pos (by omega) (by omega)) (Nat.div_le_div_right (by omega : n ≤ X.length))
        cases d with
        | zero => omega
        | succ d =>
          apply combine hb X (by omega)
          intro i
          refine step d (by omega) _ ((child_sub X i).nodup nd) ?_
          rw [child_size]
          rw [Nat.succ_mul] at sz
          exact Nat.sub_le_iff_le_add.mpr (sz.trans (by
            rw [← Nat.add_assoc]; exact Nat.add_le_add_left hq _))
    intro d hd X nd sz
    rw [Nat.mul_succ] at hd
    rw [Nat.pow_succ] at sz
    exact levels (2*(b+1)) d hd X nd (by unfold n at *; omega)

/-- There are enough levels for propagation, even counting repeated tests. -/
theorem treeRun_spec (hb : 1 ≤ b) (X : List α) (nd : X.Nodup) (sz : X.length ≤ 2^m) :
    (treeRun b m X).length + 1 ≤ (b+1)^(2*(b+1)*m) ∧
    (∀ t ∈ treeRun b m X, Strong t) ∧
    ∀ active : Finset α → Prop, (∀ t ∈ treeRun b m X, active t.1 → ∃ i, active (t.2 i)) →
      active X.toFinset → ∃ Y, Y ⊆ X.toFinset ∧ Y.card ≤ b ∧ active Y :=
  grow hb m _ le_rfl X nd sz

end General.Compressed
