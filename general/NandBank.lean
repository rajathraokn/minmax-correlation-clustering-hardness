import NandLookup

/-! Append independent lookups for the requested answer bits.
The original circuit keeps its acceptance wire. -/
namespace General.Compressed.NandCode

def bank (n q : ℕ) (base : ℕ → ℕ) (f : ℕ → ℕ → Bool) (k : ℕ) :=
  ((List.range k).map fun i => lookup (n+(3+3*q)*i) (base i) (f i) q).flatten

def portAt (n q i : ℕ) := n + (3+3*q)*(i+1) - 1

def install (c : NandCode) (q : ℕ) (base : ℕ → ℕ) (f : ℕ → ℕ → Bool) (k : ℕ) :
    NandCode := (c.1,c.2.1,c.2.2 ++ bank (wires c) q base f k)

variable {n q k : ℕ} {base : ℕ → ℕ} {f : ℕ → ℕ → Bool} {c : NandCode}

theorem bank_succ :
    bank n q base f (k+1) = bank n q base f k ++ lookup (n+(3+3*q)*k) (base k) (f k) q := by
  simp [bank,List.range_succ]

theorem bank_length : (bank n q base f k).length = (3+3*q)*k := by
  induction k with
  | zero => simp [bank]
  | succ k ih => rw [bank_succ,List.length_append,ih,lookup_length,Nat.mul_succ]

theorem bank_wf (hn : 0 < n) (h : ∀ i < k, base i + q ≤ n) :
    gatesWF n (bank n q base f k) := by
  induction k with
  | zero => simp [bank,gatesWF]
  | succ k ih =>
    rw [bank_succ,gatesWF_append,bank_length]
    exact ⟨ih (fun i hi => h i (by omega)),lookup_wf _ (by omega)
      ((h k (Nat.lt_succ_self _)).trans (Nat.le_add_right _ _))⟩

theorem port_lt {i : ℕ} (hi : i < k) : portAt n q i < n+(3+3*q)*k := by
  have := Nat.mul_le_mul_left (3+3*q) (show i+1 ≤ k from hi)
  unfold portAt
  rw [Nat.mul_succ] at this ⊢
  omega

theorem bank_wire (xs : Point) (hn : 0 < xs.length) (h : ∀ i < k, base i + q ≤ xs.length)
    {i : ℕ} (hi : i < k) :
    wire ((bank xs.length q base f k).foldl step xs) (portAt xs.length q i) =
      f i ((reads xs (base i) q).idxOf true) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let ys := (bank xs.length q base f k).foldl step xs
    have hl : ys.length = xs.length + (3+3*q)*k := by rw [length_foldl_step,bank_length]
    rw [bank_succ,List.foldl_append]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · have range := h i (Nat.lt_succ_self _)
      have e : reads ys (base i) q = reads xs (base i) q := by
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.mp hj
        exact getD_foldl_step _ _ _ (by omega)
      have b := lookup_wire ys (base i) (f i) q (by omega) (by omega)
      rw [hl,e] at b
      rw [portAt,Nat.mul_succ,← Nat.add_assoc]
      exact b
    · refine Eq.trans (getD_foldl_step ys _ _ ?_) (ih (fun j hj => h j (by omega)) lt)
      rw [hl]
      exact port_lt lt

theorem install_size : wires (install c q base f k) = wires c + (3+3*q)*k := by
  simp [install,wires,bank_length,Nat.add_assoc]

theorem install_wf (hc : WF c) (h : ∀ i < k, base i + q ≤ c.1) :
    WF (install c q base f k) := by
  have le : c.1 ≤ wires c := Nat.le_add_right _ _
  constructor
  · exact (gatesWF_append _ _ _).mpr ⟨hc.1,bank_wf (Nat.zero_le _ |>.trans_lt hc.2)
      (fun i hi => (h i hi).trans le)⟩
  · rw [install_size]
    exact hc.2.trans_le (Nat.le_add_right _ _)

theorem install_accept (hc : WF c) (x : Cube c.1) :
    output (install c q base f k) x = output c x := by
  have he : c.2.1 < (trace c x).length := by rw [trace_length]; exact hc.2
  change wire ((c.2.2 ++ bank (wires c) q base f k).foldl step (List.ofFn x)) c.2.1 = wire (trace c x) c.2.1
  rw [List.foldl_append]
  exact getD_foldl_step _ _ _ he

theorem install_wire (hc : WF c) (h : ∀ i < k, base i + q ≤ c.1) (x : Cube c.1)
    {i : ℕ} (hi : i < k) :
    wire (trace (install c q base f k) x) (portAt (wires c) q i) =
      f i ((reads (List.ofFn x) (base i) q).idxOf true) := by
  have le : c.1 ≤ wires c := Nat.le_add_right _ _
  have e := bank_wire (f := f) (base := base) (q := q) (trace c x)
    (by rw [trace_length]; exact Nat.zero_le _ |>.trans_lt hc.2)
    (fun j hj => by rw [trace_length]; exact (h j hj).trans le) hi
  have r : reads (trace c x) (base i) q = reads (List.ofFn x) (base i) q := by
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.mp hj
    have := h i hi
    exact getD_foldl_step _ _ _ (by rw [List.length_ofFn]; omega)
  rw [r,trace_length] at e
  simp only [trace,install,List.foldl_append]
  exact e

end General.Compressed.NandCode
