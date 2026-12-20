import BlockHonest
import ProjectYes

/-! Separate the projection argument from the outer wiring. It only
inspects the dimensions, operations and first-copy specification. -/
namespace General.Compressed.ClauseField.BlockPlan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option exponentiation.threshold 1700
set_option maxHeartbeats 450000
variable {m n : ℕ} (D : Decoder m n) (T : ViewTest m) (ok : ℕ → Point → Bool)
  (N w : ℕ) (c : ℕ → NandCode)

noncomputable def localInput (N w m : ℕ) (c : ℕ → NandCode) (i : ℕ) : BlockInput :=
  ⟨NandCode.formula (c i), side N, dim N, scalarPrime 261 N, rows 261 N, w, m+1⟩

noncomputable def replaceLocal : Decoder m n :=
  let U := localInput N w m c
  { D with
    coins := (U 0).tapes
    reads := (U 0).slots
    query := fun p => (U p.1).ask p.2
    answer := fun p _ a x => (U p.1).read n a (List.ofFn x)
    decode := fun p v x => (U p.1).decode m v (List.ofFn x) }

theorem projects_yes (fit : width (scalarPrime 261 N) ≤ n)
    (valid : ∀ i < T.tapes, (localInput N w m c i).Valid)
    (spec : ∀ i < T.tapes, NandCode.Witness (c i) w (m+1) m T ok i) :
    (replaceLocal D N w c).ProjectYes T ok (width (scalarPrime 261 N)) := by
  intro i hi y
  obtain ⟨σ,hs⟩ := (spec i hi).accept_inputs (Nat.succ_pos _) y
  let U := localInput N w m c i
  let inst : Fact U.q.Prime := primeFact 261 N
  have h : U.Valid := valid i hi
  obtain ⟨p,x,H⟩ := h.complete (k := T.slots) (n := n) fit m
    (NandCode.formula_width (c i)) σ (fun _ hj => (spec i hi).requested (Nat.succ_pos _) hj)
  refine ⟨p,x,fun j hj v hv => ?_⟩
  obtain ⟨short,dec,read⟩ := H j hj v hv
  refine ⟨short,fun a ha => ?_⟩
  change (if U.read n a (List.ofFn (x v j)) = p (U.ask j v a)
    then U.decode m v (List.ofFn (x v j)) else none) = some (T.answer i j y.val)
  rw [ite_eq_left (read a ha),dec]
  exact congrArg some (hs j hj)

end General.Compressed.ClauseField.BlockPlan
