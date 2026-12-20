import BlockMass

/-! The list depends only on the point word. Each request gets its
own arbitrary table strategy, with no validity premise on bit strings. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)

open Finset
open scoped Classical in
theorem sound {n K : ℕ} {δ : ℝ} (fit : width U.q ≤ n) (l : ℕ)
    (p : ℕ → Cube n) (x : ℕ → ℕ → Cube n)
    (fields : ∃ B : Finset (Solution U.θ), B.card ≤ K ∧
      ∀ (j : ℕ) (g : Tape (ZMod U.q) (U.m+1) → ZMod U.q → ZMod U.q → ZMod U.q),
        mass (fun v => Misses (Layout.outputBits (U.req j)) B (h.result j v (g v)))
          (h.test j).position (fun v a => g v (h.rows a))
          (fun y => unlabel U.q (p (digits _ _ y).val)) ≤
          δ * Fintype.card (Tape (ZMod U.q) (U.m+1)) * U.s * U.q) :
    ∃ B : Finset (Solution U.θ), B.card ≤ K ∧ ∀ j : ℕ, ∃ y : ℕ → Option (Cube U.w),
      (∀ v < U.tapes, U.decode l v (List.ofFn (x v j)) = (y v).map (NandCode.extendBits l)) ∧
      (∑ v ∈ range U.tapes, if Misses (Layout.outputBits (U.req j)) B (y v)
        then ∑ a ∈ range U.slots,
          if U.read n a (List.ofFn (x v j)) = p (U.ask j v a)
          then (1:ℝ) else 0 else 0) ≤ δ * U.tapes * U.slots := by
  obtain ⟨B,hB,H⟩ := fields
  refine ⟨B,hB,fun j => ?_⟩
  let e := tapeIndex U.q (U.m+1)
  let g := fun v => unpack U.q (List.ofFn (x (e v).val j))
  let y := total e none (fun v => h.result j v (g v))
  refine ⟨y,on_range e (fun v => ?_),?_⟩
  · rw [show y (e v).val = _ from total_at e none _ v]
    exact h.decode_eq j l v _
  · refine (h.count_le fit j p (fun v => x v j)
      (fun r => Misses (Layout.outputBits (U.req j)) B (y r))).trans ?_
    have b := H j g
    rw [Fintype.card_congr e,Fintype.card_fin,mul_assoc _ (U.s : ℝ),← Nat.cast_mul] at b
    simp only [y,e,total_at]
    exact b

end Valid
end General.Compressed.ClauseField.BlockInput
