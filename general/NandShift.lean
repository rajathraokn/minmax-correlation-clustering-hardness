import NandOutput

/-! Move an entire circuit past a fresh prefix of input bits. Its internal
wires remain available as outputs, without storing a second gate trace. -/
namespace General.Compressed.NandCode

def shift (n : ℕ) (c : NandCode) : NandCode :=
  (n+c.1,n+c.2.1,c.2.2.map fun p => (n+p.1,n+p.2))

theorem shift_size (n : ℕ) (c : NandCode) : wires (shift n c) = n + wires c := by
  simp [shift,wires,Nat.add_assoc]

theorem wire_append (pref xs : List Bool) (i : ℕ) :
    wire (pref ++ xs) (pref.length + i) = wire xs i := by
  simp only [wire, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

theorem step_shift (pref xs : List Bool) (p : ℕ × ℕ) :
    step (pref ++ xs) (pref.length + p.1, pref.length + p.2) = pref ++ step xs p := by
  simp only [step, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.append_assoc]

theorem foldl_shift (pref : List Bool) (ps : List (ℕ × ℕ)) (xs : List Bool) :
    (ps.map fun p => (pref.length + p.1, pref.length + p.2)).foldl step (pref ++ xs)
      = pref ++ ps.foldl step xs := by
  induction ps generalizing xs with
  | nil => rfl
  | cons p ps ih => simp only [List.map_cons, List.foldl_cons, step_shift, ih]

theorem gates_shift (n : ℕ) (ps : List Pos) :
    ∀ k, gatesWF k ps → gatesWF (n+k) (ps.map fun p => (n+p.1,n+p.2)) := by
  induction ps with
  | nil => intro k _; simp [gatesWF]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    intro k h
    obtain ⟨ha,hb,hg⟩ := h
    exact ⟨Nat.add_lt_add_left ha n, Nat.add_lt_add_left hb n, ih (k+1) hg⟩

theorem shift_wf (n : ℕ) {c : NandCode} (wf : WF c) : WF (shift n c) := by
  refine ⟨gates_shift n _ _ wf.1, ?_⟩
  rw [shift_size]
  exact Nat.add_lt_add_left wf.2 _

theorem shift_trace {n : ℕ} {c : NandCode} (p : Point) (hp : p.length = n)
    (x : Cube (n+c.1)) (y : Cube c.1) (e : List.ofFn x = p ++ List.ofFn y) :
    trace (shift n c) x = p ++ trace c y := by
  subst n
  unfold trace
  simp only [shift,e,foldl_shift]


end General.Compressed.NandCode
