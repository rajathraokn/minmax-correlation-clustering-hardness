import Astra.Completeness
import Astra.Transfer
import Astra.Runtime

namespace Astra
open Vertex
variable {E T : Type} {I : Instance E T}

/-- Keep every set triangle intact and pair each element's hubs. -/
theorem fallback (u : Enum (Vertex I)) : Budget u (partition I (fun _ => False)) 3 := by
  let P := partition I (fun _ => False)
  intro x
  have sub (y) (h : P.r x y) : near I x y := by
    change label (fun _ => False) x = label (fun _ => False) y at h
    cases x <;> cases y <;> simp [near, label] at * <;> assumption
  have eq := count_diff_sub u.all (near I x) (P.r x) sub
  rw [degree] at eq
  have sz : 2 ≤ count u.all (P.r x) := by
    cases x with
    | hub e i =>
      have h : count u.all (P.r (hub e i)) = 2 := by
        apply u.exact_count _ [hub e false, hub e true] (by simp)
        intro y
        change label (fun _ => False) (hub e i) = label (fun _ => False) y ↔ _
        rcases y with (⟨f,j⟩ | ⟨f,t,h⟩)
        · cases j <;> simp [label, eq_comm]
        · simp [label]
      omega
    | pin e t ht =>
      have hs : count u.all (P.r (pin e t ht)) = 3 :=
        unselected_size u ht (s := fun _ => False) id
      omega
  change count u.all (Diff (near I x) (P.r x)) ≤ 3
  omega

namespace RXC3
variable {n : Nat} (R : RXC3 n)

theorem reduction : opt R.matrix ≤ 2 ↔ Solvable R.toInstance := by
  rw [R.transfer]
  constructor
  · exact fun ⟨_, b⟩ => soundness b
  · rintro ⟨s,hs⟩
    exact ⟨partition _ s, fun x => Nat.le_of_eq (completeness R.enum hs x)⟩

theorem yes (hn : 0 < n) (h : Solvable R.toInstance) : opt R.matrix = 2 := by
  have hi := R.reduction.mpr h
  have lo : ¬ opt R.matrix ≤ 1 := by
    intro low
    obtain ⟨P,b⟩ := (R.transfer 1).mp low
    have := hub_lower R.enum (P := P) (fun x => Nat.le_trans (b x) (by decide)) ⟨0,hn⟩
    have := b (hub ⟨0,hn⟩ false)
    omega
  omega

theorem no (h : ¬ Solvable R.toInstance) : opt R.matrix = 3 := by
  have lo := mt R.reduction.mp h
  have hi := (R.transfer 3).mpr ⟨_, fallback R.enum⟩
  omega

/-- A ratio strictly below 3/2 decides RXC3 by thresholding at two.
The numerator and denominator need not be relatively prime. -/
theorem distinguish (P : Setoid (Index R.matrix)) (a d : Nat) (ratio : 2*a < 3*d)
    (approx : cost R.matrix P * d ≤ opt R.matrix * a) :
    cost R.matrix P ≤ 2 ↔ Solvable R.toInstance := by
  constructor
  · exact fun h => R.reduction.mp (opt_le.mpr ⟨P,h⟩)
  · intro h
    have ha := Nat.mul_le_mul_right a (R.reduction.mpr h)
    apply Nat.le_of_not_gt
    intro big
    have hb := Nat.mul_le_mul_right d (show 3 ≤ cost R.matrix P from big)
    omega

theorem gap_reduction (hn : 0 < n) :
    R.run = (R.matrix, 225 * n ^ 2 + 52 * n + 9) ∧
    Complete R.matrix ∧ R.matrix.length = 5 * n ∧
    (Solvable R.toInstance → opt R.matrix = 2) ∧
    (¬ Solvable R.toInstance → opt R.matrix = 3) :=
  ⟨R.run_spec, R.complete, R.matrix_length, R.yes hn, R.no⟩

end RXC3
end Astra
