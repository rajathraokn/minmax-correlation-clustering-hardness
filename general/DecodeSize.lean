import DecodeCNFTime
import GridSize

/-! The grid capacity counts clauses and literal occurrences. Variable
names are kept as wire numbers and charged by the uniform machine. -/
namespace General.Compressed.NandCode
open Cslib.Complexity Cslib.Logic.PL ClauseField

theorem formula_counts (c : NandCode) :
    (formula c).length ≤ 1 + 3*wires c ∧ (formula c).vars.length ≤ 1 + 7*wires c := by
  have gates (gs : List Pos) (k) :
      (constraints k gs).length = 3*gs.length ∧
        (constraints k gs).flatten.length = 7*gs.length := by
    induction gs generalizing k with
    | nil => simp [constraints]
    | cons g gs ih =>
      obtain ⟨len,occ⟩ := ih (k+1)
      simp [constraints,gateCNF,len,occ]
      omega
  have inputs (l : List ℕ) : (l.map mention).flatten.length = 2*l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp [mention,ih]
      omega
  obtain ⟨len,occ⟩ := gates c.2.2 c.1
  simp only [formula,CNF.vars,List.length_map,List.length_cons,List.length_append,
    List.length_range,List.flatten_cons,List.flatten_append,inputs,len,occ,wires]
  simp
  omega

theorem formula_layout (c : NandCode) {M : ℕ} (hm : 8 ≤ M) (hc : wires c ≤ M) :
    Layout (formula c) (side (M^2)) (dim (M^2)) := by
  have h : 4 ≤ M^2 := by nlinarith
  obtain ⟨l,v⟩ := formula_counts c
  have size := capacity h
  exact ⟨by have := side_large h; omega,le_trans (by nlinarith : (formula c).length ≤ M^2) size,
    le_trans (by nlinarith : (formula c).vars.length ≤ M^2) size⟩

end General.Compressed.NandCode
