import NandBankTime

/-! OR of pairs of wires using one three-gate update per pair.
The seed is a fixed false wire. -/
namespace General.Compressed.NandCode

def accumulate (n : ℕ) (p : Pos) : List Pos :=
  [(n-1,n-1),p,(n,n+1)]

theorem accumulate_wf {n : ℕ} (hn : 0 < n) {p : Pos} (ha : p.1 < n) (hb : p.2 < n) :
    gatesWF n (accumulate n p) := by
  simp [accumulate,gatesWF]
  omega

theorem accumulate_wire (xs : Point) {p : Pos} (ha : p.1 < xs.length) (hb : p.2 < xs.length) :
    wire ((accumulate xs.length p).foldl step xs) (xs.length+2) =
      (wire xs (xs.length-1) || (wire xs p.1 && wire xs p.2)) := by
  have g := gate_eq xs _ (accumulate_wf (by omega) ha hb)
  have e0 := g 0 (by simp [accumulate])
  have e1 := g 1 (by simp [accumulate])
  have e2 := g 2 (by simp [accumulate])
  have keep (j) (hj : j < xs.length) :
      wire ((accumulate xs.length p).foldl step xs) j = wire xs j :=
    getD_foldl_step xs _ _ hj
  simp only [accumulate,List.getElem_cons_succ,List.getElem_cons_zero,Nat.add_zero]
    at e0 e1 e2 keep ⊢
  rw [e2,e1,e0,keep _ ha,keep _ hb,keep _ (show xs.length-1 < xs.length by omega)]
  cases wire xs (xs.length-1) <;> cases wire xs p.1 <;> cases wire xs p.2 <;> rfl

def dot (n : ℕ) (p : ℕ → Pos) (k : ℕ) :=
  seed n false ++ ((List.range k).map fun i => accumulate (n+3+3*i) (p i)).flatten

variable {n k : ℕ} {p : ℕ → Pos}
theorem dot_succ :
    dot n p (k+1) = dot n p k ++ accumulate (n+3+3*k) (p k) := by
  simp [dot,List.range_succ]

theorem dot_length : (dot n p k).length = 3+3*k := by
  induction k with
  | zero => simp [dot,seed]
  | succ k ih => rw [dot_succ,List.length_append,ih]; simp [accumulate,Nat.mul_succ,Nat.add_assoc]

theorem dot_wf (hn : 0 < n) (h : ∀ i < k, (p i).1 < n ∧ (p i).2 < n) :
    gatesWF n (dot n p k) := by
  induction k with
  | zero => simpa [dot] using seed_wf hn false
  | succ k ih =>
    have := h k (Nat.lt_succ_self _)
    rw [dot_succ,gatesWF_append,dot_length,← Nat.add_assoc]
    exact ⟨ih (fun i hi => h i (by omega)),accumulate_wf (by omega) (by omega) (by omega)⟩

theorem dot_wire (xs : Point) (hn : 0 < xs.length)
    (h : ∀ i < k, (p i).1 < xs.length ∧ (p i).2 < xs.length) :
    wire ((dot xs.length p k).foldl step xs) (xs.length+(3+3*k)-1) = true ↔
      ∃ i < k, wire xs (p i).1 = true ∧ wire xs (p i).2 = true := by
  induction k with
  | zero =>
    rw [show xs.length+(3+3*0)-1 = xs.length+2 by omega]
    simpa [dot] using seed_wire xs hn false
  | succ k ih =>
    let ys := (dot xs.length p k).foldl step xs
    have hl : ys.length = xs.length + (3+3*k) := by rw [length_foldl_step,dot_length]
    obtain ⟨ha,hb⟩ := h k (Nat.lt_succ_self _)
    have e := accumulate_wire ys (p := p k) (by omega) (by omega)
    rw [hl] at e
    have a : wire ys (p k).1 = wire xs (p k).1 := getD_foldl_step _ _ _ ha
    have b : wire ys (p k).2 = wire xs (p k).2 := getD_foldl_step _ _ _ hb
    rw [dot_succ,List.foldl_append,show xs.length+(3+3*(k+1))-1 =
      xs.length+(3+3*k)+2 by omega,Nat.add_assoc xs.length 3 (3*k),e,a,b,
      Bool.or_eq_true,Bool.and_eq_true]
    unfold ys
    rw [ih (fun i hi => h i (by omega))]
    constructor
    · rintro (⟨i,hi,ok⟩|ok)
      · exact ⟨i,by omega,ok⟩
      · exact ⟨k,by omega,ok⟩
    · rintro ⟨i,hi,ok⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · exact Or.inr ok
      · exact Or.inl ⟨i,lt,ok⟩

end General.Compressed.NandCode
