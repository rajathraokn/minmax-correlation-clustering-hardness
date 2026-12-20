import NandBlock

/-! An accumulator starts at the old circuit output. Every equality costs
seven NAND gates, independently of the values being compared. -/
namespace General.Compressed.NandCode

def checks (n : ℕ) (ps : ℕ → Pos) (k : ℕ) : List Pos :=
  ((List.range k).map fun i => equalityBlock (n+7*i) (ps i)).flatten

theorem checks_succ (n : ℕ) (ps : ℕ → Pos) (k : ℕ) :
    checks n ps (k+1) = checks n ps k ++ equalityBlock (n+7*k) (ps k) := by
  simp [checks,List.range_succ]

theorem checks_length (n : ℕ) (ps : ℕ → Pos) (k : ℕ) :
    (checks n ps k).length = 7*k := by
  induction k with
  | zero => simp [checks]
  | succ k ih =>
    rw [checks_succ,List.length_append,ih]
    simp [equalityBlock,Nat.mul_succ]

def InRange (n : ℕ) (ps : ℕ → Pos) (k : ℕ) : Prop :=
  ∀ i < k, (ps i).1 < n ∧ (ps i).2 < n

theorem checks_wf {n : ℕ} {ps : ℕ → Pos} {k : ℕ} (h : InRange n ps k) :
    gatesWF n (checks n ps k) := by
  induction k with
  | zero => simp [checks,gatesWF]
  | succ k ih =>
    rw [checks_succ, gatesWF_append,checks_length]
    obtain ⟨ha,hb⟩ := h k (by omega)
    exact ⟨ih (fun i hi => h i (by omega)), block_wf (by omega) (by omega)⟩

theorem checks_correct (xs : Point) (ps : ℕ → Pos) (k : ℕ) (h : InRange xs.length ps k) :
    wire ((checks xs.length ps k).foldl step xs) (xs.length + 7*k - 1) =
      (wire xs (xs.length-1) &&
        (List.range k).all fun i => wire xs (ps i).1 == wire xs (ps i).2) := by
  induction k with
  | zero => simp [checks]
  | succ k ih =>
    let ys := (checks xs.length ps k).foldl step xs
    have hl : ys.length = xs.length + 7*k := by rw [length_foldl_step,checks_length]
    obtain ⟨ha,hb⟩ := h k (by omega)
    have hstep := block_result ys (ps k) (by omega) (by omega)
    rw [hl] at hstep
    have hidx : xs.length + 7 * (k + 1) - 1 = xs.length + 7 * k + 6 := by omega
    rw [checks_succ,List.foldl_append,hidx,hstep]
    unfold ys
    rw [ih (fun i hi => h i (by omega))]
    have keep (i : ℕ) (hi : i < xs.length) :
        wire ((checks xs.length ps k).foldl step xs) i = wire xs i :=
      getD_foldl_step xs _ _ hi
    rw [keep _ ha, keep _ hb]
    simp [List.range_succ,Bool.and_assoc]

def start (c : NandCode) : List Pos :=
  c.2.2 ++ [(c.2.1,c.2.1),(wires c,wires c)]

def enforce (c : NandCode) (ps : ℕ → Pos) (k : ℕ) : NandCode :=
  (c.1, wires c + 2 + 7*k - 1, start c ++ checks (wires c+2) ps k)

theorem enforce_size (c : NandCode) (ps : ℕ → Pos) (k : ℕ) :
    wires (enforce c ps k) = wires c + 2 + 7*k := by
  simp only [wires,enforce,start,List.length_append,List.length_cons,List.length_nil,checks_length]
  omega

theorem enforce_wires_wf {c : NandCode} (wf : WF c) {ps : ℕ → Pos} {k : ℕ}
    (h : InRange (wires c) ps k) : WF (enforce c ps k) := by
  constructor
  · have hs : gatesWF c.1 (start c) := by
      rw [start,gatesWF_append]
      have ho := wf.2
      refine ⟨wf.1, ?_⟩
      change gatesWF (wires c) _
      simp [gatesWF,ho]
    have hl : c.1 + (start c).length = wires c + 2 := by simp [start,wires,Nat.add_assoc]
    refine (gatesWF_append c.1 _ _).mpr ⟨hs, ?_⟩
    rw [hl]
    apply checks_wf
    intro i hi
    obtain ⟨ha,hb⟩ := h i hi
    omega
  · rw [enforce_size]
    change wires c + 2 + 7*k - 1 < _
    omega

theorem enforce_wf {c : NandCode} (wf : WF c) {ps : ℕ → Pos} {k : ℕ}
    (h : InRange c.1 ps k) : WF (enforce c ps k) := by
  refine enforce_wires_wf wf (fun i hi => ?_)
  obtain ⟨ha,hb⟩ := h i hi
  exact ⟨ha.trans_le (Nat.le_add_right _ _),hb.trans_le (Nat.le_add_right _ _)⟩

end General.Compressed.NandCode
