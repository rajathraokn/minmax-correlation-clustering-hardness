import ShortSlice

/-! Polynomial-time computation of fixed-width slices of a packed view. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

theorem shortSlice_eq (n start width : ℕ) (w : Point) :
    List.ofFn (shortSlice n start width w) =
      (List.range n).map fun i =>
        if decide (width ≤ i) = true then false else w.getD (start + i) false := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, shortSlice]
    by_cases h : i < width
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]

variable {X : Type} {ι : X ↪ List Bool}

theorem shortSlice_poly {n start width : X → ℕ} {w : X → Point}
    (hn : ComputableInPolyTime n ι encUnary) (hs : ComputableInPolyTime start ι encUnary)
    (hb : ComputableInPolyTime width ι encUnary) (hw : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => List.ofFn (shortSlice (n x) (start x) (width x) (w x)))
      ι encPoint := by
  have z : ComputableInPolyTime (fun p => p) (encProd ι encUnary) (encProd ι encUnary) := id'
  have cond : ComputableInPolyTime (fun p : X × ℕ => decide (width p.1 ≤ p.2))
      (encProd ι encUnary) encBool := unary_le' (hb.comp z.fst') z.snd'
  have get : ComputableInPolyTime (fun p : X × ℕ => (w p.1).getD (start p.1 + p.2) false)
      (encProd ι encUnary) encBool :=
    listGetDWithInput (hw.comp z.fst') (unary_add' (hs.comp z.fst') z.snd') false
  have row : ComputableInPolyTime (fun p : X × ℕ =>
      if decide (width p.1 ≤ p.2) = true then false else (w p.1).getD (start p.1 + p.2) false)
      (encProd ι encUnary) encBool :=
    ComputableInPolyTime.ite cond (const false) get
  have m := mapWithInput (f := fun (x : X) (i : ℕ) =>
      if decide (width x ≤ i) = true then false else (w x).getD (start x + i) false)
    (list := fun x => List.range (n x)) (unary_range' hn) row
  simp_rw [shortSlice_eq]
  exact m

theorem shortBlock_poly {n s b d : X → ℕ} {w : X → Point}
    (hn : ComputableInPolyTime n ι encUnary) (hs : ComputableInPolyTime s ι encUnary)
    (hb : ComputableInPolyTime b ι encUnary) (hd : ComputableInPolyTime d ι encUnary)
    (hw : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => List.ofFn (shortSlice (n x) (s x + d x * b x) (b x) (w x)))
      ι encPoint :=
  shortSlice_poly hn (unary_add' hs (unary_mul' hd hb)) hb hw

end General.Compressed

