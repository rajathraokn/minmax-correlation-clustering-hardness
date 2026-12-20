import Inner

/-! Restrict a local decoder to short inputs and short outputs. The packing
data (coins, reads, symbol, width, queries and answers) is unchanged. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

noncomputable def Inner.guard {m n} (I : Inner m n) : Inner m n := by
  classical
  exact { I with decode := fun z r x => if Short I.width x then
    (I.decode z r x).filter (fun a => decide (Short I.symbol a)) else none }

/-- Every position at or beyond `b` carries a false bit. -/
def shortWord (b : ℕ) (w : Point) : Bool :=
  (List.range w.length).all fun j => if decide (b ≤ j) = true then !(w.getD j false) else true

theorem shortWord_iff {n : ℕ} (b : ℕ) (x : Cube n) :
    shortWord b (List.ofFn x) = true ↔ Short b x := by
  unfold shortWord Short
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have := h i.val (by simp)
    simpa [hi, List.getD_eq_getElem?_getD] using this
  · intro h j hj
    rw [List.length_ofFn, List.mem_range] at hj
    by_cases hb : b ≤ j
    · have := h ⟨j, hj⟩ hb
      simp [hb, List.getD_eq_getElem?_getD, hj, this]
    · simp [hb]

theorem shortWord_poly {X : Type} {ι : X ↪ List Bool} {b : X → ℕ} {w : X → Point}
    (hb : ComputableInPolyTime b ι encUnary) (hw : ComputableInPolyTime w ι encPoint) :
    ComputableInPolyTime (fun x => shortWord (b x) (w x)) ι encBool := by
  have z : ComputableInPolyTime (fun p => p) (encProd ι encUnary) (encProd ι encUnary) := id'
  have cond : ComputableInPolyTime (fun p : X × ℕ => decide (b p.1 ≤ p.2))
      (encProd ι encUnary) encBool := unary_le' (hb.comp z.fst') z.snd'
  have get : ComputableInPolyTime (fun p : X × ℕ => !((w p.1).getD p.2 false))
      (encProd ι encUnary) encBool :=
    bool_not.comp (listGetDWithInput (hw.comp z.fst') z.snd' false)
  have row : ComputableInPolyTime (fun p : X × ℕ =>
      if decide (b p.1 ≤ p.2) = true then !((w p.1).getD p.2 false) else true)
      (encProd ι encUnary) encBool :=
    ComputableInPolyTime.ite cond get (const true)
  exact allWithInput (test := fun (x : X) (j : ℕ) =>
      if decide (b x ≤ j) = true then !((w x).getD j false) else true)
    (list := fun x => List.range (w x).length) (unary_range' (length_list' hw)) row

theorem Inner.guard_decode {m n} (I : Inner m n) (z : Pos) (r : ℕ) (x : Cube n) (a : Cube m) :
    I.guard.decode z r x = some a ↔
      Short I.width x ∧ Short I.symbol a ∧ I.decode z r x = some a := by
  unfold Inner.guard
  dsimp only
  split
  · rename_i h
    simp only [Option.filter_eq_some_iff, decide_eq_true_eq]
    tauto
  · rename_i h
    simp [h]

variable {A C : ℕ} {m : CNF ℕ → ℕ} {I : ∀ φ, Inner (m φ) (bitBudget A C φ)}

/-- The guarded check rejects long block inputs and long guesses before
running the original check. -/
noncomputable def InnerMachine.guard (M : InnerMachine I) :
    InnerMachine (fun φ => (I φ).guard) where
  coins := M.coins
  reads := M.reads
  symbol := M.symbol
  width := M.width
  query := M.query
  read := M.read
  read_time := M.read_time
  read_eq := M.read_eq
  check z := if shortWord (I z.1.1).width z.2.1 = true then
    (if shortWord (I z.1.1).symbol z.2.2 = true then M.check z else false) else false
  check_time := by
    let E := encProd encInner (encProd encPoint encPoint)
    have z : ComputableInPolyTime (fun p => p) E E := id'
    have φ := z.fst'.fst'
    exact ComputableInPolyTime.ite (shortWord_poly (M.width.comp φ) z.snd'.fst')
      (ComputableInPolyTime.ite (shortWord_poly (M.symbol.comp φ) z.snd'.snd')
        M.check_time (const false)) (const false)
  check_eq φ p r x a := by
    dsimp only
    by_cases hx : Short (I φ).width x
    · rw [ite_eq_left ((shortWord_iff _ x).mpr hx)]
      by_cases ha : Short (I φ).symbol a
      · rw [ite_eq_left ((shortWord_iff _ a).mpr ha), M.check_eq, decide_eq_decide,
          Inner.guard_decode]
        tauto
      · rw [ite_eq_right (fun h => ha ((shortWord_iff _ a).mp h))]
        symm
        rw [decide_eq_false_iff_not, Inner.guard_decode]
        tauto
    · rw [ite_eq_right (fun h => hx ((shortWord_iff _ x).mp h))]
      symm
      rw [decide_eq_false_iff_not, Inner.guard_decode]
      tauto


end General.Compressed

