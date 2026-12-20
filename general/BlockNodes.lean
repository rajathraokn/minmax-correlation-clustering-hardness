import BlockInput

/-! Indexed instructions for the three literal locations, quotient
locations and extra input locations. The latter use the assignment
tag and look up a binary variable name by its first occurrence. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)

omit [Fact U.q.Prime] in
theorem lookup_eq (v : ℕ) (i : Fin U.m) :
    U.lookup v i.val = (h.layout.addr v i).val := by
  simp only [lookup,Layout.addr]
  split
  next b => rw [dite_eq_right (not_lt.mpr (of_decide_eq_true b))]
  next b =>
    simp only [decide_eq_true_eq,not_le] at b
    rw [dite_eq_left b]
    have e := Residues.digit_eq (finFunctionFinEquiv.symm
      ⟨_,b⟩ : Address U.b U.m) i
    rwa [Equiv.apply_symm_apply] at e

theorem tag_zero : h.tags none = 0 :=
  (marked_eq _ (.inl 0)).trans (show ((0 : ℕ) : ZMod U.q) = 0 from Nat.cast_zero)

theorem tag_succ (i : Fin U.m) : h.tags (some i) = ((3+i.val : ℕ) : ZMod U.q) :=
  marked_eq _ (.inr i)

theorem node_orig (j : ℕ) (v : Fin U.tapes) (c : Fin (U.m+1)) (a : Read U.m) :
    (U.node j v.val c.val (finSumFinEquiv a).val : ZMod U.q) =
      h.layout.location h.baseMap h.tags (tailPoint ((tapeIndex _ _).symm v).1) a c := by
  cases a with
  | inl a =>
    have hj : ¬ 3 ≤ a.val := not_le.mpr a.isLt
    have ha : ¬ 3+U.m ≤ a.val := by omega
    cases c using Fin.cases with
    | zero =>
      change (U.node j v.val 0 a.val : ZMod U.q) = _
      rw [Layout.location,Fin.cons_zero,h.tag_zero]
      simp [node,hj,ha]
    | succ c =>
      change (U.node j v.val (c.val+1) a.val : ZMod U.q) = _
      simp only [node,hj,ha,decide_false,Bool.false_eq_true,ite_false,Nat.succ_ne_zero,
        Nat.add_sub_cancel,Layout.location,Fin.cons_succ,grid,Layout.whereAt]
      rw [← show (fun r : Fin U.m => (pointArg U.q U.m v.val r.val : ZMod U.q)) =
        tailPoint ((tapeIndex _ _).symm v).1 from funext (pointArg_eq v)]
      refine Residues.cast_grid h.baseMap (embed_eq _) _ _ _ (fun b => ?_)
      rw [h.lookup_eq,baseMap,embed_eq]
      exact congrArg (fun p : ℕ × Bool => ((h.layout.addr p.1 c).val : ZMod U.q)) (lit_eq U.θ a b)
  | inr a =>
    have hj : 3 ≤ 3+a.val := Nat.le_add_right _ _
    have ha : ¬ 3+U.m ≤ 3+a.val := by omega
    cases c using Fin.cases with
    | zero =>
      change (U.node j v.val 0 (3+a.val) : ZMod U.q) = _
      rw [Layout.location,Fin.cons_zero,h.tag_succ]
      simp [node,hj,ha]
    | succ c =>
      change (U.node j v.val (c.val+1) (3+a.val) : ZMod U.q) = _
      simp only [node,hj,ha,decide_true,ite_true,Nat.succ_ne_zero,decide_false,
        Bool.false_eq_true,ite_false,Nat.add_sub_cancel,Layout.location,Fin.cons_succ]
      exact pointArg_eq v c

theorem node_eq (j : ℕ) (v : Fin U.tapes) (c : Fin (U.m+1)) (a : Read U.m ⊕ Fin U.w) :
    (U.node j v.val c.val (U.index a).val : ZMod U.q) =
      (h.layout.withBits h.baseMap h.tags (U.req j)).ask
        ((tapeIndex _ _).symm v).1 a c := by
  cases a with
  | inl a => exact h.node_orig j v c a
  | inr a =>
    change (U.node j v.val c.val (3+U.m+a.val) : ZMod U.q) =
      h.layout.variablePoint h.baseMap h.tags (U.req j a) c
    have le : 3+U.m ≤ 3+U.m+a.val := Nat.le_add_right _ _
    cases c using Fin.cases with
    | zero => simp [node,le,Layout.variablePoint,h.tag_zero]
    | succ c =>
      simp only [node,le,decide_true,ite_true,Fin.val_succ,Nat.succ_ne_zero,decide_false,
        Bool.false_eq_true,ite_false,Nat.add_sub_cancel,Nat.add_sub_cancel_left,
        Layout.variablePoint,Fin.cons_succ]
      rw [h.lookup_eq,baseMap,embed_eq]
      rfl

end Valid
end General.Compressed.ClauseField.BlockInput
