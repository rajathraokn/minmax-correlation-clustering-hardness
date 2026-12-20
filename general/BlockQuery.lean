import BlockNodes
import BlockLabels
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)

open Finset Polynomial
theorem node_cast (j) : h.nodes j = ((U.index j).val : ZMod U.q) := by
  rw [← h.node_val,ZMod.natCast_zmod_val]

theorem marked_interp (u : ℕ → ℕ) (g : (Read U.m ⊕ Fin U.w) → ZMod U.q)
    (hu : ∀ j : (Read U.m ⊕ Fin U.w), (u (U.index j).val : ZMod U.q) = g j) (x : ℕ) :
    (Residues.interp U.q U.size u x : ZMod U.q) =
      (Lagrange.interpolate univ h.nodes g).eval
        (x : ZMod U.q) := by
  let t := h.nodes
  have le : U.size ≤ U.q := (Nat.le_add_right _ _).trans h.room
  let v : ℕ → ZMod U.q := fun i => i
  have inj : Set.InjOn v (range U.size) := by
    intro i hi j hj e
    simpa only [v,ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le le),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le le)] using congrArg ZMod.val e
  have E : Lagrange.interpolate univ t g =
      Lagrange.interpolate (range U.size) v (fun i => (u i : ZMod U.q)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ inj ?_ ?_
    · simpa only [card_range,card_univ,size,Read,Fintype.card_sum,Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := univ) (v := t) g t.injective.injOn
    intro i hi
    let j : (Read U.m ⊕ Fin U.w) := U.index.symm ⟨i,mem_range.mp hi⟩
    have e : (U.index j).val = i := by simp [j]
    have at_i : v i = t j := by rw [show t j = _ from h.node_cast j,e]
    rw [at_i,Lagrange.eval_interpolate_at_node g t.injective.injOn (mem_univ j),← hu j,e]
  rw [Residues.cast_interp,E]

theorem marked_nodal (x : ℕ) :
    (Residues.product U.q U.size (fun j => Residues.sub U.q x j) : ZMod U.q) =
      Forced.zeroAt h.nodes (x : ZMod U.q) := by
  rw [Residues.cast_product,← Fin.prod_univ_eq_prod_range,
    ← Equiv.prod_comp (U.index),Forced.zeroAt,Lagrange.eval_nodal]
  refine prod_congr rfl fun j _ => ?_
  rw [Residues.cast_sub,h.node_cast]

theorem ask_eq (j : ℕ) (v : Tape (ZMod U.q) (U.m+1)) (a : Fin U.s) (z : ZMod U.q) :
    U.ask j (tapeIndex _ _ v).val (slotIndex _ _ (a,z)).val =
      (digits _ _ ((h.test j).position v a z)).val := by
  obtain ⟨d,r⟩ := slot_parts a z
  rw [ask,d,r]
  apply number_eq
  intro c
  have e := h.marked_interp _ _ (h.node_eq j (tapeIndex _ _ v) c) (U.size+a.val)
  rw [Equiv.symm_apply_apply] at e
  have sh := shift_eq (tapeIndex _ _ v) c z
  rw [Equiv.symm_apply_apply] at sh
  have row : ((U.size+a.val : ℕ) : ZMod U.q) = h.rows a := by
    rw [← h.row_val,ZMod.natCast_zmod_val]
  unfold coord
  dsimp only
  rw [Nat.cast_add,Nat.cast_mul,e,h.marked_nodal,sh,row]
  rfl

end Valid
end General.Compressed.ClauseField.BlockInput
