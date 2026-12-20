import NandTime

/-! Inputs occupy the initial wires. Each following wire is the NAND
of two earlier wires. An explicit output index survives dead gates. -/
namespace General.Compressed.NandCode

def gatesWF : ℕ → List (ℕ × ℕ) → Prop
  | _, [] => True
  | k, (a, b) :: gs => a < k ∧ b < k ∧ gatesWF (k + 1) gs

def WF (c : NandCode) : Prop :=
  gatesWF c.1 c.2.2 ∧ c.2.1 < wires c

theorem gatesWF_append (k : ℕ) (gs1 gs2 : List (ℕ × ℕ)) :
    gatesWF k (gs1 ++ gs2) ↔ gatesWF k gs1 ∧ gatesWF (k + gs1.length) gs2 := by
  induction gs1 generalizing k with
  | nil => simp [gatesWF]
  | cons g gs ih =>
    obtain ⟨a, b⟩ := g
    have e : k + ((a, b) :: gs).length = k + 1 + gs.length := by
      rw [List.length_cons]; omega
    rw [e]
    simp only [List.cons_append, gatesWF, ih, and_assoc, iff_self]

theorem gatesWF_replicate (m : ℕ) : ∀ k, 0 < k → gatesWF k (List.replicate m (0, 0)) := by
  induction m with
  | zero => intro k _; simp [gatesWF]
  | succ m ih =>
    intro k hk
    simp only [List.replicate_succ, gatesWF]
    exact ⟨hk, hk, ih (k + 1) (by omega)⟩

theorem wf_pad (M : ℕ) {c : NandCode} (h : WF c) : WF (pad M c) := by
  obtain ⟨hg,ho⟩ := h
  refine ⟨(gatesWF_append _ _ _).mpr ⟨hg, gatesWF_replicate _ _ (lt_of_le_of_lt (Nat.zero_le _) ho)⟩, ?_⟩
  simp only [pad, wires, List.length_append, List.length_replicate] at *
  omega

def step (xs : List Bool) (g : ℕ × ℕ) : List Bool :=
  xs ++ [!(xs.getD g.1 false && xs.getD g.2 false)]

theorem length_foldl_step (xs : List Bool) (gs : List (ℕ × ℕ)) :
    (List.foldl step xs gs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih]
    simp [step]
    omega

theorem getD_foldl_step (ys : List Bool) (es : List (ℕ × ℕ)) (j : ℕ)
    (hj : j < ys.length) :
    (List.foldl step ys es).getD j false = ys.getD j false := by
  induction es generalizing ys with
  | nil => rfl
  | cons e es ih =>
    have hj' : j < (step ys e).length := by
      simp only [step, List.length_append, List.length_singleton]; omega
    rw [List.foldl_cons, ih (step ys e) hj']
    simp [step, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]

theorem prefix_value (xs : List Bool) (gs es : List (ℕ × ℕ)) (j : ℕ)
    (hj : j < xs.length + gs.length) :
    (List.foldl step xs (gs ++ es)).getD j false
      = (List.foldl step xs gs).getD j false := by
  rw [List.foldl_append]
  exact getD_foldl_step _ es j (by rw [length_foldl_step]; exact hj)

def output (c : NandCode) (x : Cube c.1) :=
  (c.2.2.foldl step (List.ofFn x)).getD c.2.1 false

theorem output_pad (M : ℕ) {c : NandCode} (h : WF c) (x : Cube c.1) :
    output (pad M c) x = output c x := by
  exact prefix_value (List.ofFn x) c.2.2 _ c.2.1 (by rw [List.length_ofFn]; exact h.2)

abbrev Solution (c : NandCode) := {x : Cube c.1 // output c x = true}

def padEquiv (M : ℕ) {c : NandCode} (h : WF c) :
    Solution c ≃ Solution (pad M c) where
  toFun x := ⟨x.val, (output_pad M h x.val).trans x.property⟩
  invFun x := ⟨x.val, (output_pad M h x.val).symm.trans x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end General.Compressed.NandCode
