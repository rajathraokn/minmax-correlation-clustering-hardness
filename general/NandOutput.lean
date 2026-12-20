import NandChecks

namespace General.Compressed.NandCode

theorem start_result {c : NandCode} (wf : WF c) (x : Cube c.1) :
    wire ((start c).foldl step (List.ofFn x)) (wires c + 2 - 1) = output c x := by
  let ys := c.2.2.foldl step (List.ofFn x)
  have hl : ys.length = wires c := by rw [length_foldl_step,List.length_ofFn]; rfl
  have ho : c.2.1 < ys.length := hl.symm ▸ wf.2
  let gs : List Pos := [(c.2.1,c.2.1),(wires c,wires c)]
  have hw : gatesWF ys.length gs := by simp [gs,gatesWF,hl,wf.2]
  have h0 := gate_eq ys gs hw 0 (by simp [gs])
  have h1 := gate_eq ys gs hw 1 (by simp [gs])
  simp only [hl,Nat.add_zero,gs,List.getElem_cons_zero,List.getElem_cons_succ] at h0 h1
  have hold : wire (gs.foldl step ys) c.2.1 = wire ys c.2.1 := getD_foldl_step _ _ _ ho
  rw [start,List.foldl_append,show wires c + 2 - 1 = wires c + 1 by omega]
  change wire (gs.foldl step ys) (wires c + 1) = wire ys c.2.1
  unfold gs at hold ⊢
  rw [h1,h0,hold]
  simp

def trace (c : NandCode) (x : Cube c.1) := c.2.2.foldl step (List.ofFn x)

theorem trace_length (c : NandCode) (x : Cube c.1) : (trace c x).length = wires c := by
  rw [trace,length_foldl_step,List.length_ofFn]
  rfl

theorem enforce_trace {c : NandCode} (wf : WF c) {ps : ℕ → Pos} {k : ℕ}
    (h : InRange (wires c) ps k) (x : Cube c.1) :
    output (enforce c ps k) x = (output c x &&
      (List.range k).all fun i => wire (trace c x) (ps i).1 == wire (trace c x) (ps i).2) := by
  let ys := (start c).foldl step (List.ofFn x)
  have hl : ys.length = wires c + 2 := by
    rw [length_foldl_step,List.length_ofFn]
    simp [start,wires,Nat.add_assoc]
  have h' : InRange ys.length ps k := by
    intro i hi
    obtain ⟨ha,hb⟩ := h i hi
    rw [hl]
    omega
  have eq := checks_correct ys ps k h'
  rw [hl] at eq
  have keep (i : ℕ) (hi : i < wires c) : wire ys i = wire (trace c x) i :=
    prefix_value _ _ _ _ (by rw [List.length_ofFn]; exact hi)
  have same :
      ((List.range k).all fun i => wire ys (ps i).1 == wire ys (ps i).2) =
      ((List.range k).all fun i => wire (trace c x) (ps i).1 == wire (trace c x) (ps i).2) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range]
    exact forall_congr' fun i => forall_congr' fun hi => by
      rw [keep _ (h i hi).1,keep _ (h i hi).2]
  change wire (((start c) ++ checks (wires c+2) ps k).foldl step (List.ofFn x))
    (wires c+2+7*k-1) = _
  rw [List.foldl_append,eq,same]
  unfold ys
  rw [start_result wf]

theorem enforce_output {c : NandCode} (wf : WF c) {ps : ℕ → Pos} {k : ℕ}
    (h : InRange c.1 ps k) (x : Cube c.1) :
    output (enforce c ps k) x = (output c x &&
      (List.range k).all fun i => wire (List.ofFn x) (ps i).1 == wire (List.ofFn x) (ps i).2) := by
  have hw : InRange (wires c) ps k := by
    intro i hi
    obtain ⟨ha,hb⟩ := h i hi
    exact ⟨ha.trans_le (Nat.le_add_right _ _),hb.trans_le (Nat.le_add_right _ _)⟩
  have keep (i : ℕ) (hi : i < c.1) : wire (trace c x) i = wire (List.ofFn x) i :=
    getD_foldl_step _ _ _ (by simpa using hi)
  rw [enforce_trace wf hw]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range]
  apply and_congr_right
  intro _
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [keep _ (h i hi).1,keep _ (h i hi).2]

end General.Compressed.NandCode
