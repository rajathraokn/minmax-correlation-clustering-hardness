import BlockQuery
import BlockCheck
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {X Y : Type} {k : ℕ}

def total (e : X ≃ Fin k) (fallback : Y) (f : X → Y) (i : ℕ) :=
  if hi : i < k then f (e.symm ⟨i,hi⟩) else fallback

theorem total_at (e : X ≃ Fin k) (fallback : Y) (f : X → Y) (x : X) :
    total e fallback f (e x).val = f x := by simp [total]

theorem on_range (e : X ≃ Fin k) {P : ℕ → Prop} (h : ∀ x, P (e x).val) :
    ∀ i < k, P i := by
  intro i hi
  simpa only [Equiv.apply_symm_apply] using h (e.symm ⟨i,hi⟩)

namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)
open Finset
open scoped Classical in
theorem count_le {n : ℕ} (fit : width U.q ≤ n) (j : ℕ) (p x : ℕ → Cube n)
    (active : ℕ → Prop) :
    (∑ v ∈ range U.tapes, if active v then ∑ a ∈ range U.slots,
      if U.read n a (List.ofFn (x v)) = p (U.ask j v a) then (1:ℝ) else 0 else 0) ≤
    mass (fun v => active (tapeIndex _ _ v).val) (h.test j).position
      (fun v a => unpack U.q (List.ofFn (x (tapeIndex _ _ v).val)) (h.rows a))
      (fun y => unlabel U.q (p (digits _ _ y).val)) := by
  unfold mass tapes slots
  rw [BitTable.range_equiv (tapeIndex U.q (U.m+1))]
  refine sum_le_sum fun v _ => ?_
  split
  · rw [BitTable.range_equiv (slotIndex U.q U.s), Fintype.sum_prod_type]
    refine sum_le_sum fun a _ => sum_le_sum fun z _ => ?_
    rw [h.read_eq,h.ask_eq]
    split
    next eq => dsimp only; rw [← eq,label_eq fit]; simp [LineTest.hit]
    next => unfold LineTest.hit; split <;> norm_num
  · exact le_rfl

end Valid
end General.Compressed.ClauseField.BlockInput
