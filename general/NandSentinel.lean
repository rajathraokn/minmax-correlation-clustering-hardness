import NandScanTime

/-! One additional state allows a permanent rejection state. The
existing machine then examines q+1 bits per read. The extra bit is
irrelevant, provided both possible empty-block values map to zero. -/
namespace General.Compressed.NandCode

theorem extended_read (xs : Point) (base q : ℕ) :
    let a := (reads xs base q).idxOf true
    let b := (reads xs base (q+1)).idxOf true
    (a < q ∧ b = a) ∨ (a = q ∧ (b = q ∨ b = q+1)) := by
  induction q generalizing base with
  | zero =>
    rw [reads_succ,List.idxOf_cons]
    cases wire xs base <;> simp [reads]
  | succ q ih =>
    have h := ih (base+1)
    rw [reads_succ xs base (q+1),reads_succ xs base q,List.idxOf_cons,List.idxOf_cons]
    cases wire xs base <;> simp ; omega

theorem extended_mod (xs : Point) (base q : ℕ) :
    (reads xs base (q+1)).idxOf true % (q+1) % q = (reads xs base q).idxOf true % q := by
  rcases extended_read xs base q with ⟨h,e⟩|⟨e,h|h⟩
  · rw [e,Nat.mod_eq_of_lt (by omega : (reads xs base q).idxOf true < q+1)]
  · rw [e,h,Nat.mod_eq_of_lt (Nat.lt_succ_self _)]
  · rw [e,h,Nat.mod_self,Nat.zero_mod,Nat.mod_self]

def advance (q : ℕ) (T : ℕ → ℕ → ℕ → ℕ) (i a b : ℕ) := T i a (b%q)

theorem extended_travel (xs : Point) (q init : ℕ) (base : ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ)
    (k : ℕ) (bounds : ∀ i < k, base i + q ≤ xs.length) :
    travel (step xs (0,0)) (q+1) init base (advance q T) k = travel xs q init base T k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same : reads (step xs (0,0)) (base k) q = reads xs (base k) q := by
      refine List.map_congr_left fun j hj => ?_
      have := List.mem_range.mp hj
      have := bounds k (Nat.lt_succ_self _)
      exact getD_foldl_step xs [(0,0)] _ (by omega)
    rw [travel,travel,ih (fun i hi => bounds i (by omega)),advance,extended_mod,same]

def sentinel (n q init : ℕ) (base : ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ) (k : ℕ) : NandCode :=
  (n,reg (n+1) (q+1) k 0,(0,0)::scan (n+1) (q+1) init base (advance q T) k)

variable {n q init k : ℕ} {base : ℕ → ℕ} {T : ℕ → ℕ → ℕ → ℕ}

theorem sentinel_size :
    wires (sentinel n q init base T k) = cursor (n+1) (q+1) k := by
  simp only [wires,sentinel,List.length_cons]
  rw [← scan_length (init := init) (base := base) (T := advance q T)]
  omega

theorem sentinel_wf (hn : 0 < n) (hb : ∀ j < k, base j + q ≤ n) :
    WF (sentinel n q init base T k) := by
  constructor
  · exact ⟨hn,hn,scan_wf (n := n+1) (by omega) (fun j hj => by have := hb j hj; omega)⟩
  · rw [sentinel_size]
    exact reg_lt (Nat.succ_pos _)

theorem sentinel_output (hq : 0 < q) (hb : ∀ j < k, base j + q ≤ n)
    (hi : init ≤ q) (ht : ∀ j < k, ∀ a ≤ q, ∀ b < q, T j a b ≤ q) (x : Cube n) :
    output (sentinel n q init base T k) x = true ↔ travel (List.ofFn x) q init base T k = 0 := by
  let xs := List.ofFn x
  have hl : (step xs (0,0)).length = n+1 := by simp [step,xs]
  have h := scan_state (step xs (0,0)) (k := k) (base := base) (T := advance q T)
    (by omega) (fun j hj => by have := hb j hj; omega) (Nat.lt_succ_of_le hi)
    (fun j hj a ha b _ => Nat.lt_succ_of_le
      (ht j hj a (Nat.le_of_lt_succ ha) _ (Nat.mod_lt b hq)))
  have e := h.2 0 (Nat.succ_pos _)
  rw [hl,extended_travel xs q init base T k (by simpa [xs] using hb),eq_comm (a := 0)] at e
  exact e

end General.Compressed.NandCode
