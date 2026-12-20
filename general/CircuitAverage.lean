import FirstCircuit
import SampledData
import WitnessData

/-! A single source interface for the composed circuit and both sampling
steps. Use 2t for sampling so that dropping the suffix still fits the
graph error budget. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace StarShape
variable {m : ℕ} {G : StarGame m} (H : StarShape G) {c : ℕ → NandCode} {i : ℕ}

noncomputable def circuitAverage (n w : ℕ) (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height)
    (S : Finset (NandCode.Solution (c i))) :=
  Sampling.ideal (fun j : Fin n => H.count (i,j.val))
    (fun j r => H.degree (i,G.center (i,j.val) r.val))
    (fun j r s => G.circuitCost (c := c) (i := i) w l f S j.val r.val s.val)

theorem circuit_bound {n t : ℕ} (hn : 0 < n) (ht : 0 < t)
    (w : ℕ) (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height)
    (S : Finset (NandCode.Solution (c i)))
    (h : H.circuitAverage (c := c) (i := i) n w l f S ≤ 1 / (32 * (t : ℝ)^2)) :
    let game := H.expand (2*t) (by positivity)
    (∑ j ∈ Finset.range n, ∑ r ∈ Finset.range game.coins, ∑ s ∈ Finset.range game.reads,
      game.circuitCost (c := c) (i := i) w l f S j r s) ≤
      1 / (8 * (t : ℝ)^2) * ((game.coins * game.reads * n : ℕ) : ℝ) := by
  have eq : 1 / (32 * (t : ℝ)^2) = 1 / (8 * ((2*t : ℕ) : ℝ)^2) := by
    push_cast
    ring
  have h' := Sampling.rectangle hn (by positivity : 0 < 2*t)
    (fun j => H.count (i,j.val)) (fun j r => H.degree (i,G.center (i,j.val) r.val))
    (fun j => (H.rows _).1) (fun j r => (H.edges _).1)
    (fun j => (H.rows _).2) (fun j r => (H.edges _).2)
    (fun j r s => G.circuitCost (c := c) (i := i) w l f S j.val r.val s.val)
    (fun _ _ _ => by simp only [StarGame.circuitCost]; split_ifs <;> norm_num) (h.trans_eq eq)
  dsimp only
  simp_rw [Finset.sum_range]
  refine h'.trans ?_
  have e : 1 / (4 * ((2*t : ℕ) : ℝ)^2) ≤ 1 / (8 * (t : ℝ)^2) := by
    apply one_div_le_one_div_of_le (by positivity)
    push_cast
    nlinarith
  rw [Nat.mul_right_comm]
  exact mul_le_mul_of_nonneg_right e (Nat.cast_nonneg _)

end StarShape
end General.Compressed
