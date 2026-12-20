import BlockLabels

/-! The residual sees exactly the original nodes. Only the degree of
the transverse column and the row offset change. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)

theorem node_left (i : Read U.m) : (h.nodes (.inl i)).val = (finSumFinEquiv i).val :=
  h.node_val (.inl i)

theorem node_right (i : Fin U.w) : (h.nodes (.inr i)).val = 3+U.m+i.val :=
  h.node_val (.inr i)

theorem equation_eq (j : ℕ) (v : Tape (ZMod U.q) (U.m+1)) (xs : Point) :
    U.equation (tapeIndex _ _ v).val xs = true ↔
      (h.test j).check v.1 (fun t => unpack U.q xs t.val 0) := by
  let i := tapeIndex _ _ v
  have eq := eqn_correct h.base U.θ h.layout
    (pointArg U.q U.m i.val) (fun j => value U.q j 0 xs)
  have e : (fun r : Fin U.m => (pointArg U.q U.m i.val r.val : ZMod U.q)) =
      tailPoint v.1 := by
    simpa only [i,Equiv.symm_apply_apply] using funext (pointArg_eq i)
  rw [e] at eq
  simp only [equation,decide_eq_true_eq,test,Layout.decoderNodes,Forced.nodes,
    Layout.withBits,Forced.extra,Layout.forced,unpack,h.node_left,ZMod.val_zero]
  exact eq

theorem accept_eq (j : ℕ) (v : Tape (ZMod U.q) (U.m+1)) (xs : Point) :
    U.accept (tapeIndex _ _ v).val xs = true ↔ (h.test j).Accept v (unpack U.q xs) := by
  have hs : U.size = 3+(U.m+U.w) := Nat.add_assoc _ _ _
  have card : Fintype.card (Read U.m ⊕ Fin U.w) = 3+(U.m+U.w) := by
    simp [Read,Nat.add_assoc]
  have e := degrees_spec h.row (show U.degree*(3+(U.m+U.w)) < U.q by rw [← hs]; exact h.col)
    h.rows (fun i => (h.row_val i).trans (by rw [hs])) xs
  simp only [accept,Bool.and_eq_true,h.equation_eq j,e,widthOK,List.all_eq_true,
    decide_eq_true_eq,Nodes.Accept,card,and_assoc]
  rfl

theorem bits_eq (xs : Point) :
    U.wordBits xs = List.ofFn (Layout.localBits h.nodes (unpack U.q xs)) := by
  apply List.ext_getElem
  · simp [wordBits]
  · intro i h1 h2
    have eq (z : ZMod U.q) : z = 1 ↔ z.val = 1 := by
      exact ⟨fun hz => by rw [hz,ZMod.val_one],fun hz => ZMod.val_injective _ (by rw [hz,ZMod.val_one])⟩
    simp only [wordBits,List.getElem_map,List.getElem_range,List.getElem_ofFn,
      Layout.localBits,eq,value_val,h.node_right,ZMod.val_zero]

theorem decode_eq (j l : ℕ) (v : Tape (ZMod U.q) (U.m+1)) (xs : Point) :
    U.decode l (tapeIndex _ _ v).val xs =
      (h.result j v (unpack U.q xs)).map (NandCode.extendBits l) := by
  classical
  by_cases ok : (h.test j).Accept v (unpack U.q xs)
  · rw [decode,ite_eq_left ((h.accept_eq j v xs).mpr ok),guess,h.bits_eq]
    unfold test at ok
    unfold result Layout.decodeBits
    rw [ite_eq_left ok]
    rfl
  · rw [decode,ite_eq_right (mt (h.accept_eq j v xs).mp ok)]
    unfold test at ok
    unfold result Layout.decodeBits
    rw [ite_eq_right ok]
    rfl

end Valid
end General.Compressed.ClauseField.BlockInput
