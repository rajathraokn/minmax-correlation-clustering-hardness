import PlaneBranch

/-! A common polynomial on the whole pencil of surviving lines.
The polynomial equation is written in coordinates centered at o. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def coord (p : F × F) : Vec F 2 := fun i => if i = 0 then p.1 else p.2

noncomputable def centered (o : F × F) (P : MvPolynomial (Fin 2) F) (a : F × F) :=
  word P (coord (a-o))

omit [Fintype F] [DecidableEq F] in
theorem centered_low (o : F × F) (P : MvPolynomial (Fin 2) F) (hp : P.totalDegree ≤ d) :
    BiLow d (centered o P) := by
  intro a b
  have hc (i : Fin 2) : Low 1 (fun z : F => coord (a+z • b-o) i) := by
    have e : (fun z : F => coord (a+z • b-o) i) =
        fun z : F => coord (a-o) i + z*coord b i := by
      funext z
      by_cases h : i = 0 <;> simp [coord,h] <;> ring
    rw [e]
    exact affine _ _
  simpa only [Nat.mul_one,centered] using substitute P hp (fun z : F => coord (a+z • b-o)) hc

def through (o : F × F) (z s : F) : F × F := (s,o.2-o.1*z+s*z)

omit [Fintype F] [DecidableEq F] in
theorem through_coord (o : F × F) (z s : F) :
    coord (through o z s - o) = (s-o.1) • coord (1,z) := by
  funext i
  by_cases h : i = 0 <;> simp [coord,h,through] ; ring

omit [Fintype F] [DecidableEq F] in
theorem fan_line (o : F × F) (P : Polynomial (MvPolynomial (Fin 2) F))
    (c a z : F) (g : Polynomial F) (hd : g.natDegree ≤ d)
    (root : (P.map (ray (coord (1,z)))).eval g = 0) (center : g.eval 0 = c)
    (simple : a * ((P.map (ray (coord (1,z)))).derivative.eval g).eval 0 = 1) (s : F) :
    centered o (branch d P c a) (through o z s) = g.eval (s-o.1) := by
  rw [centered,through_coord]
  exact branch_line P c a _ g hd root center simple _

end General.Compressed.LineTest
