import QueryPoint

/-! The two uniformity hypotheses of scalarTest are discharged.
The only parameter of the resulting outer test beyond its numerical
constants is the weak geometric test at the indicated field sizes. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def queryIndex (k A C : ℕ) (φ : CNF ℕ) (i j : ℕ) :=
  let q := modulus k A C φ
  let n := radius A C φ
  if decide (tapesN q n ≤ i) then 0 else
    if decide (slices k A C φ * q ≤ j) then 0 else
      number q n (coordinate k A C φ i (j/q) (j%q))

theorem queryIndex_time (k A C : ℕ) :
    ComputableInPolyTime (fun z : CNF ℕ × Pos => queryIndex k A C z.1 z.2.1 z.2.2)
      (encProd encCNF encPos) encUnary := by
  have p := fst encCNF encPos
  have y := snd encCNF encPos
  have w := fst (encProd encCNF encPos) encUnary
  have q : ComputableInPolyTime (fun z : CNF ℕ × Pos => modulus k A C z.1)
      (encProd encCNF encPos) encUnary := (scalarPrime_time k A C).comp p
  have e := number_time q (fun z => (primeFact k (paddedSize A C z.1)).out.pos)
    (unary_add' ((dim_time A C).comp p) (const 1)) ((space_time k A C).comp p)
    (u := fun z => coordinate k A C z.1 z.2.1 (z.2.2 / modulus k A C z.1) (z.2.2 % modulus k A C z.1))
    (coordinate_time k A C (p.comp w) (y.fst'.comp w)
      ((unary_div' y.snd' q).comp w) ((unary_mod' y.snd' q).comp w) (snd _ _))
  exact ComputableInPolyTime.ite (unary_le' ((tapes_time k A C).comp p) y.fst') (const 0)
    (ComputableInPolyTime.ite (unary_le' ((slots_time k A C).comp p) y.snd') (const 0) e)

theorem queryIndex_eq (k A C : ℕ) (φ : CNF ℕ) (i j : ℕ) :
    (outerTable k A C φ).test.query i j = queryIndex k A C φ i j := by
  let N := paddedSize A C φ
  let q := scalarPrime k N
  let n := dim N+1
  let s := rows k N
  let B := outerTable k A C φ
  change (if hi : i < tapesN q n then if hj : j < s*q then
    (B.point (B.ask (B.tape.symm ⟨i,hi⟩) (B.slot.symm ⟨j,hj⟩))).val else 0 else 0) =
    if decide (tapesN q n ≤ i) then 0 else if decide (s*q ≤ j) then 0 else
      number q n (coordinate k A C φ i (j/q) (j%q))
  by_cases hi : i < tapesN q n
  · rw [dite_eq_left hi,ite_eq_right (by simp [not_le.mpr hi])]
    by_cases hj : j < s*q
    · rw [dite_eq_left hj,ite_eq_right (by simp [not_le.mpr hj])]
      let r := ((slotIndex q s).symm ⟨j,hj⟩).1
      let z := ((slotIndex q s).symm ⟨j,hj⟩).2
      have e : (slotIndex q s (r,z)).val = j := by simp [r,z]
      rw [slot_val] at e
      have div : j/q = r.val := by
        rw [← e,Nat.add_mul_div_left _ _ (NeZero.pos q),Nat.div_eq_of_lt z.val_lt,zero_add]
      have md : j%q = z.val := by rw [← e,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt z.val_lt]
      rw [div,md]
      exact (number_eq _ _ (coordinate_eq k A C φ ⟨i,hi⟩ r z)).symm
    · simp [hj,not_lt.mp hj]
  · simp [hi,not_lt.mp hi]

theorem scalar_query_time (k A C : ℕ) :
    ComputableInPolyTime (fun z : CNF ℕ × Pos =>
      (outerTable k A C z.1).test.atPos z.2) (encProd encCNF encPos) encUnary := by
  simp_rw [ViewTest.atPos,queryIndex_eq]
  exact queryIndex_time k A C

noncomputable def uniformOuter (a A C : ℕ) (lineTest : ∀ φ, LineHyp a (paddedSize A C φ)) :
    OuterTest (fun φ => width (modulus (5+a*2) A C φ))
      (fun φ => 1 / (side (paddedSize A C φ) : ℝ)) :=
  scalarTest a A C lineTest (scalar_query_time _ A C) (scalar_accept_time _ A C)

end General.Compressed.ClauseField
