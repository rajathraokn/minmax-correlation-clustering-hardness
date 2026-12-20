import NandSelect

/-! Reverse priority scan. The table entry at index k is the fallback
when none of the k input bits is set. -/
namespace General.Compressed.NandCode

def lookup (n base : ℕ) (f : ℕ → Bool) (k : ℕ) :=
  seed n (f k) ++ ((List.range k).map fun i =>
    select (n+3+3*i) (k-1-i+base) (f (k-1-i))).flatten

def reads (xs : Point) (base k : ℕ) :=
  (List.range k).map fun i => wire xs (i+base)

theorem reads_succ (xs : Point) (base k : ℕ) :
    reads xs base (k+1) = wire xs base :: reads xs (base+1) k := by
  simp only [reads,List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro i _
  rw [show i.succ+base = i+(base+1) by omega]

theorem lookup_succ (n base : ℕ) (f : ℕ → Bool) (k : ℕ) :
    lookup n base f (k+1) = lookup n (base+1) (fun j => f (j+1)) k ++
      select (n+3+3*k) base (f 0) := by
  simp only [lookup,List.range_succ,List.map_append,List.map_singleton,List.flatten_append,
    List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,
    Nat.add_sub_cancel,Nat.sub_self,Nat.zero_add]
  have e : (List.range k).map (fun i => select (n+3+3*i) (k-i+base) (f (k-i))) =
      (List.range k).map (fun i => select (n+3+3*i) (k-1-i+(base+1)) (f (k-1-i+1))) := by
    refine List.map_congr_left fun i hi => ?_
    have := List.mem_range.mp hi
    rw [show k-1-i+(base+1) = k-i+base by omega,show k-1-i+1 = k-i by omega]
  rw [e]

theorem lookup_length (n base : ℕ) (f : ℕ → Bool) (k : ℕ) :
    (lookup n base f k).length = 3+3*k := by
  induction k generalizing base f with
  | zero => simp [lookup,seed]
  | succ k ih =>
    rw [lookup_succ,List.length_append,ih]
    simp [select,Nat.mul_succ,Nat.add_assoc]

theorem lookup_wf {n base k : ℕ} (f : ℕ → Bool) (hn : 0 < n) (h : base+k ≤ n) :
    gatesWF n (lookup n base f k) := by
  induction k generalizing base f with
  | zero => simpa [lookup] using seed_wf hn (f 0)
  | succ k ih =>
    rw [lookup_succ,gatesWF_append,lookup_length,← Nat.add_assoc]
    exact ⟨ih _ (by omega),select_wf (by omega) _⟩

theorem lookup_wire (xs : Point) (base : ℕ) (f : ℕ → Bool) (k : ℕ)
    (hn : 0 < xs.length) (h : base+k ≤ xs.length) :
    wire ((lookup xs.length base f k).foldl step xs) (xs.length+(3+3*k)-1) =
      f ((reads xs base k).idxOf true) := by
  induction k generalizing base f with
  | zero =>
    rw [show xs.length+(3+3*0)-1 = xs.length+2 by omega]
    simpa [lookup,reads] using seed_wire xs hn (f 0)
  | succ k ih =>
    let ys := (lookup xs.length (base+1) (fun j => f (j+1)) k).foldl step xs
    have hl : ys.length = xs.length + (3+3*k) := by rw [length_foldl_step,lookup_length]
    have s := select_wire ys (i := base) (by omega) (f 0)
    rw [hl,← Nat.add_assoc] at s
    have keep : wire ys base = wire xs base := getD_foldl_step _ _ _ (by omega)
    rw [lookup_succ,List.foldl_append,show xs.length+(3+3*(k+1))-1 =
      xs.length+3+3*k+2 by omega,s,keep,Nat.add_assoc xs.length 3 (3*k)]
    unfold ys
    rw [ih _ _ (by omega),reads_succ,List.idxOf_cons]
    cases wire xs base <;> simp

end General.Compressed.NandCode
