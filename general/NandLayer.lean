import NandColumnTime

/-! A parallel bank of next-state outputs, all using the same previous
state and input block. Every port uses the full column cost. -/
namespace General.Compressed.NandCode

def layer (n q base : ℕ) (s : ℕ → ℕ) (T : ℕ → ℕ → ℕ) (k : ℕ) :=
  ((List.range k).map fun i =>
    column (n+columnCost q*i) q base s (fun a b => decide (i = T a (b%q)))).flatten

def outlet (n q i : ℕ) := n + columnCost q*(i+1) - 1

variable {n q k base : ℕ} {s : ℕ → ℕ} {T : ℕ → ℕ → ℕ}

theorem layer_succ :
    layer n q base s T (k+1) = layer n q base s T k ++
      column (n+columnCost q*k) q base s (fun a b => decide (k = T a (b%q))) := by
  simp [layer,List.range_succ]

theorem layer_length : (layer n q base s T k).length = columnCost q*k := by
  induction k with
  | zero => simp [layer]
  | succ k ih => rw [layer_succ,List.length_append,ih,column_length,Nat.mul_succ]

theorem layer_wf (hn : 0 < n) (hb : base+q ≤ n) (hs : ∀ i < q, s i < n) :
    gatesWF n (layer n q base s T k) := by
  induction k with
  | zero => simp [layer,gatesWF]
  | succ k ih =>
    rw [layer_succ,gatesWF_append,layer_length]
    exact ⟨ih,column_wf (by omega) (by omega) (fun i hi =>
      (hs i hi).trans_le (Nat.le_add_right _ _))⟩

theorem outlet_lt {i : ℕ} (hi : i < k) : outlet n q i < n+columnCost q*k := by
  have b := Nat.mul_le_mul_left (columnCost q) (show i+1 ≤ k from hi)
  have c : 0 < columnCost q := by unfold columnCost; omega
  unfold outlet
  rw [Nat.mul_succ] at b ⊢
  omega

theorem layer_wire (xs : Point) (hn : 0 < xs.length) (hb : base+q ≤ xs.length)
    (hs : ∀ i < q, s i < xs.length) {a : ℕ} (ha : a < q)
    (hot : ∀ i < q, wire xs (s i) = true ↔ i = a) {i : ℕ} (hi : i < k) :
    wire ((layer xs.length q base s T k).foldl step xs) (outlet xs.length q i) = true ↔
      i = T a ((reads xs base q).idxOf true % q) := by
  induction k with
  | zero => omega
  | succ k ih =>
    let ys := (layer xs.length q base s T k).foldl step xs
    have hl : ys.length = xs.length + columnCost q*k := by rw [length_foldl_step,layer_length]
    rw [layer_succ,List.foldl_append]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · have h (j) (hj : j < q) : wire ys (s j) = true ↔ j = a := by
        rw [show wire ys (s j) = wire xs (s j) from getD_foldl_step _ _ _ (hs _ hj)]
        exact hot _ hj
      have e : reads ys base q = reads xs base q := by
        refine List.map_congr_left fun j hj => ?_
        have := List.mem_range.mp hj
        exact getD_foldl_step _ _ _ (by omega)
      have b := column_wire ys (base := base) (f := fun u v => decide (i = T u (v%q)))
        (by omega) (by omega) (fun j hj => by have := hs j hj; omega) ha h
      rw [hl,e] at b
      rw [outlet,Nat.mul_succ,← Nat.add_assoc,b,decide_eq_true_eq]
    · have h := outlet_lt (n := xs.length) (q := q) lt
      rw [← hl] at h
      refine Iff.trans ?_ (ih lt)
      exact iff_of_eq (congrArg (· = true) (getD_foldl_step ys _ _ h))

end General.Compressed.NandCode
