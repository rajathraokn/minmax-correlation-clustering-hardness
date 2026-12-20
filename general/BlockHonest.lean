import BlockMass

/-! A single point word for every requested block of the assignment.
The proof extends both strategies to all natural indices with explicit defaults. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
namespace Valid
variable {U : BlockInput} [Fact U.q.Prime] (h : U.Valid)

include h in
theorem complete {n k : ℕ} (fit : width U.q ≤ n) (l : ℕ)
    (small : ∀ c ∈ U.θ, c.length ≤ 3) (σ : Solution U.θ)
    (mentions : ∀ j < k, ∀ i, U.req j i ∈ U.θ.vars) :
    ∃ (p : ℕ → Cube n) (x : ℕ → ℕ → Cube n), ∀ j < k, ∀ v < U.tapes,
      Short (width U.q) (x v j) ∧
      U.decode l v (List.ofFn (x v j)) =
        some (NandCode.extendBits l (Layout.outputBits (U.req j) σ)) ∧
      ∀ a < U.slots, U.read n a (List.ofFn (x v j)) = p (U.ask j v a) := by
  classical
  obtain ⟨f,F⟩ := h.layout.decoder_complete h.baseMap h.tags h.nodes h.rows h.disj small σ
  let g := fun j v => if hj : j < k then (F _ (mentions j hj) v).choose else fun _ _ => 0
  let p := total (digits U.q (U.m+1)) (fun _ : Fin n => false) (fun a => label n (f a))
  let x := fun v j => total (tapeIndex U.q (U.m+1)) (fun _ : Fin n => false)
    (fun t => store n (g j t)) v
  refine ⟨p,x,fun j hj => on_range (tapeIndex U.q (U.m+1)) (fun v => ?_)⟩
  have H := (F _ (mentions j hj) v).choose_spec
  have dec : h.result j v (g j v) = some (Layout.outputBits (U.req j) σ) := by
    rw [show g j v = _ from dite_eq_left hj]
    exact H.1
  simp only [x,total_at]
  refine ⟨store_short _ _,?_,on_range (slotIndex U.q U.s) (fun ⟨a,z⟩ => ?_)⟩
  · rw [h.decode_eq j,store_eq fit,dec,Option.map_some]
  · rw [h.read_eq,h.ask_eq,store_eq fit]
    simp only [p,total_at,g,dite_eq_left hj]
    exact congrArg (label n) (H.2 a z).symm

end Valid
end General.Compressed.ClauseField.BlockInput
