import NandLayerTime

/-! A deterministic q-state machine reading one arbitrary q-bit block
per step. The initial register also consumes real NAND gates. -/
namespace General.Compressed.NandCode

def cursor (n q k : ℕ) := n+3*q+columnCost q*q*k
def reg (n q k i : ℕ) :=
  if decide (k = 0) then portAt n 0 i else outlet (cursor n q (k-1)) q i

def scan (n q init : ℕ) (base : ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ) (k : ℕ) :=
  bank n 0 (fun _ => 0) (fun i _ => decide (i = init)) q ++
    ((List.range k).map fun j =>
      layer (cursor n q j) q (base j) (reg n q j) (T j) q).flatten

def travel (xs : Point) (q init : ℕ) (base : ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ
  | 0 => init
  | k+1 => T k (travel xs q init base T k) ((reads xs (base k) q).idxOf true % q)

variable {n q init k : ℕ} {base : ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ}

theorem cursor_succ : cursor n q (k+1) = cursor n q k + columnCost q*q := by
  rw [cursor,cursor,Nat.mul_succ,← Nat.add_assoc]

theorem reg_lt {i : ℕ} (hi : i < q) : reg n q k i < cursor n q k := by
  cases k with
  | zero => simpa [reg,cursor] using (port_lt (n := n) (q := 0) hi)
  | succ k =>
    rw [cursor_succ]
    simpa [reg] using (outlet_lt (n := cursor n q k) (q := q) hi)

theorem scan_succ : scan n q init base T (k+1) =
    scan n q init base T k ++ layer (cursor n q k) q (base k) (reg n q k) (T k) q := by
  simp [scan,List.range_succ]

theorem scan_length : n+(scan n q init base T k).length = cursor n q k := by
  induction k with
  | zero => simp [scan,cursor,bank_length]
  | succ k ih => rw [scan_succ,List.length_append,← Nat.add_assoc,ih,layer_length,cursor_succ]

theorem scan_wf (hn : 0 < n) (hb : ∀ i < k, base i + q ≤ n) :
    gatesWF n (scan n q init base T k) := by
  induction k with
  | zero =>
    simp only [scan,List.range_zero,List.map_nil,List.flatten_nil,List.append_nil]
    exact bank_wf hn (fun _ _ => by simp)
  | succ k ih =>
    rw [scan_succ,gatesWF_append,scan_length]
    have le : n ≤ cursor n q k := by unfold cursor; omega
    exact ⟨ih (fun i hi => hb i (by omega)),layer_wf (hn.trans_le le)
      ((hb k (by omega)).trans le) (fun _ hi => reg_lt hi)⟩

theorem scan_state (xs : Point) (hn : 0 < xs.length) (hb : ∀ i < k, base i + q ≤ xs.length)
    (hi : init < q) (ht : ∀ j < k, ∀ a < q, ∀ b < q, T j a b < q) :
    travel xs q init base T k < q ∧ ∀ i < q,
      wire ((scan xs.length q init base T k).foldl step xs) (reg xs.length q k i) = true ↔
        i = travel xs q init base T k := by
  induction k with
  | zero =>
    refine ⟨hi,fun i h => ?_⟩
    have eq := bank_wire (base := fun _ => 0) (f := fun i _ => decide (i = init))
      (q := 0) xs hn (fun _ _ => by simp) h
    simp only [scan,List.range_zero,List.map_nil,List.flatten_nil,List.append_nil,
      reg,decide_true,ite_true,travel]
    rw [eq,decide_eq_true_eq]
  | succ k ih =>
    obtain ⟨ha,hot⟩ := ih (fun i h => hb i (by omega)) (fun j h => ht j (by omega))
    have range := hb k (Nat.lt_succ_self _)
    refine ⟨ht k (by omega) _ ha _ (Nat.mod_lt _ (by omega)),fun i h => ?_⟩
    let ys := (scan xs.length q init base T k).foldl step xs
    have hl : ys.length = cursor xs.length q k := by rw [length_foldl_step,scan_length]
    have le : xs.length ≤ ys.length := by unfold ys; rw [length_foldl_step]; omega
    have eq := layer_wire ys (T := T k) (base := base k) (s := reg xs.length q k)
      (hn.trans_le le) (range.trans le) (fun j hj => by rw [hl]; exact reg_lt hj) ha hot h
    have e : reads ys (base k) q = reads xs (base k) q := by
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.mp hj
      exact getD_foldl_step _ _ _ (by omega)
    rw [hl,e] at eq
    rw [scan_succ,List.foldl_append,travel]
    simpa only [reg,Nat.succ_ne_zero,decide_false,Bool.false_eq_true,ite_false,Nat.add_sub_cancel] using eq

end General.Compressed.NandCode
