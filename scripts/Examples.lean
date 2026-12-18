import Astra

namespace Astra.Tests

def smallYes : RXC3 3 where
  rows := Vector.replicate 3 ⟨0,1,2,by decide,by decide,by decide⟩
  columns := by unfold Three; decide

def smallNo : RXC3 4 where
  rows := #v[⟨1,2,3,by decide,by decide,by decide⟩,
             ⟨0,2,3,by decide,by decide,by decide⟩,
             ⟨0,1,3,by decide,by decide,by decide⟩,
             ⟨0,1,2,by decide,by decide,by decide⟩]
  columns := by unfold Three; decide

example : opt smallYes.matrix = 2 := by
  apply smallYes.yes (by decide)
  refine ⟨fun i => i = 0, fun e => ⟨0, ?_, rfl, fun _ _ h => h⟩⟩
  exact Or.inl (by simp [smallYes])

example : opt smallNo.matrix = 3 := by
  apply smallNo.no
  rintro ⟨s,h⟩
  have inc : ∀ i j, smallNo.toInstance.inc i j ↔ i ≠ j := by decide
  obtain ⟨i,_,si,_⟩ := h 0
  obtain ⟨j,hj,sj,_⟩ := h i
  have diff := (inc i j).mp hj
  have fresh : ∀ i j : Fin 4, ∃ k, k ≠ i ∧ k ≠ j := by decide
  obtain ⟨k,ki,kj⟩ := fresh i j
  obtain ⟨_,_,_,uniq⟩ := h k
  exact diff ((uniq i ((inc k i).mpr ki) si).trans (uniq j ((inc k j).mpr kj) sj).symm)

#guard smallYes.run.2 == 2190
#guard smallNo.run.1 == rawMatrix smallNo.table
#guard (rawMatrix smallYes.table).all (fun row => row.length == 15 && row.count true == 5)
#guard rawMatrix [] == []

end Astra.Tests

namespace Astra.Tests
open SAT

def repeated : Formula (Fin 1) (Fin 1) := fun _ => (0,true)
def conflict : Formula (Fin 2) (Fin 1) := fun p => (0, p.1 == 0)

example : opt (output repeated).matrix = 2 :=
  (threeSAT_gap repeated).1 ⟨fun _ => true, fun _ => ⟨0,rfl⟩⟩

example : opt (output conflict).matrix = 3 := by
  apply (threeSAT_gap conflict).2
  rintro ⟨x,h⟩
  obtain ⟨i,hi⟩ := h 0
  obtain ⟨j,hj⟩ := h 1
  change x 0 = true at hi
  change x 0 = false at hj
  grind

#guard (output repeated).matrix.length == 630
#guard (output conflict).matrix.length == 1050
end Astra.Tests

namespace Astra.Tests
open SAT

def emptyFormula : Formula (Fin 0) (Fin 0) := fun p => Fin.elim0 p.1

example : opt (output emptyFormula).matrix = 2 := by
  apply (threeSAT_gap emptyFormula).1
  exact ⟨fun _ => false, fun i => Fin.elim0 i⟩

#guard (output emptyFormula).matrix.length == 105

end Astra.Tests

namespace Astra.Tests
open Ordered

/-- Different orderings of a triple must stay distinct. -/
def rotations : Family := [[0,1,2], [1,2,0], [2,0,1]]

theorem rotations_regular : Regular rotations := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  intro i
  simp [rotations]
  omega

example : opt (reduce rotations) = 2 := by
  apply rotations_regular.gap.2.2.1
  refine ⟨fun s => s = [0,1,2], ?_⟩
  intro i hi
  refine ⟨[0,1,2], by decide, ?_, rfl, fun _ _ _ h => h⟩
  simp [rotations] at hi
  simp; grind

#guard (reduce rotations).all (fun row => row.length == 15 && row.count true == 5)
#guard SAT.pad3 ([] : List Nat) == none
#guard SAT.pad3 [1,2] == some (1,1,2)
#guard SAT.pad3 [1,2,3,4] == none
end Astra.Tests

namespace Astra.Tests
open SAT

example : opt (widthReduce (n := 0) [[]]) = 3 := by
  apply (width_gap _).2.2
  simp [WidthThree]

example : opt (widthReduce (n := 1) [[(0,true)],[(0,true),(0,false)]]) = 2 := by
  apply (width_gap _).2.1
  exact ⟨fun _ => true, by simp⟩

example : opt (widthReduce (n := 1) [[(0,true),(0,true),(0,true),(0,true)]]) = 3 := by
  apply (width_gap _).2.2
  simp [WidthThree]

end Astra.Tests
