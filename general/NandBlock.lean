import NandPad

namespace General.Compressed.NandCode

abbrev wire (xs : Point) (j : ℕ) := xs.getD j false

/-- Each gate can be read from the final vector using its original
indices, since all its inputs precede it. -/
theorem gate_eq (xs : Point) (gs : List Pos) (wf : gatesWF xs.length gs)
    (j : ℕ) (hj : j < gs.length) :
    let ys := gs.foldl step xs
    wire ys (xs.length + j) = !(wire ys gs[j].1 && wire ys gs[j].2) := by
  induction gs generalizing xs j with
  | nil => simp at hj
  | cons g gs ih =>
    obtain ⟨a,b⟩ := g
    obtain ⟨ha,hb,hg⟩ := wf
    have hl : (step xs (a,b)).length = xs.length+1 := by simp [step]
    cases j with
    | zero =>
      change wire (gs.foldl step (step xs (a,b))) (xs.length + 0) =
        !(wire (((a,b)::gs).foldl step xs) a && wire (((a,b)::gs).foldl step xs) b)
      unfold wire
      rw [getD_foldl_step xs _ _ ha, getD_foldl_step xs _ _ hb, Nat.add_zero,
        getD_foldl_step (step xs (a,b)) _ _ (by omega)]
      simp [step,List.getD_eq_getElem?_getD]
    | succ j =>
      have h := ih (step xs (a,b)) (by rw [hl]; exact hg) j (by simpa using hj)
      simp only [List.foldl_cons, List.getElem_cons_succ]
      simp only [hl] at h
      rw [show xs.length + (j+1) = xs.length + 1 + j by omega]
      exact h

/-- Compute XNOR of the selected wires, then AND with the last old wire. -/
def equalityBlock (n : ℕ) (p : Pos) : List Pos :=
  [(p.1,p.2),(p.1,n),(p.2,n),(n+1,n+2),(n+3,n+3),(n-1,n+4),(n+5,n+5)]

theorem block_wf {n : ℕ} {p : Pos} (ha : p.1 < n) (hb : p.2 < n) :
    gatesWF n (equalityBlock n p) := by
  simp [equalityBlock,gatesWF]
  omega

theorem block_result (xs : Point) (p : Pos)
    (ha : p.1 < xs.length) (hb : p.2 < xs.length) :
    wire ((equalityBlock xs.length p).foldl step xs) (xs.length+6) =
      (wire xs (xs.length-1) && (wire xs p.1 == wire xs p.2)) := by
  have g := gate_eq xs _ (block_wf ha hb)
  have h0 := g 0 (by simp [equalityBlock])
  have h1 := g 1 (by simp [equalityBlock])
  have h2 := g 2 (by simp [equalityBlock])
  have h3 := g 3 (by simp [equalityBlock])
  have h4 := g 4 (by simp [equalityBlock])
  have h5 := g 5 (by simp [equalityBlock])
  have h6 := g 6 (by simp [equalityBlock])
  simp only [equalityBlock, List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_zero] at h0 h1 h2 h3 h4 h5 h6
  unfold equalityBlock
  rw [h6,h5,h4,h3,h2,h1,h0]
  have keep (i) (hi : i < xs.length) :
      wire ((equalityBlock xs.length p).foldl step xs) i = wire xs i :=
    getD_foldl_step xs _ _ hi
  unfold equalityBlock at keep
  rw [keep _ ha, keep _ hb, keep (xs.length-1) (by omega)]
  cases wire xs p.1 <;> cases wire xs p.2 <;> simp

end General.Compressed.NandCode
