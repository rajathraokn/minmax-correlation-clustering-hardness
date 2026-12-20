import BlockUniform
import PackTime

/-! The acceptance machine compares the whole proposed answer. Any
nonzero padding beyond the designated input bits makes the check fail. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def compareGuess (u : BlockInput) (l v : ℕ) (xs ys : Point) :=
  u.accept v xs && decide (List.ofFn (u.guess l xs) = ys)

theorem compareGuess_eq (u : BlockInput) (l v : ℕ) (xs : Point) (y : Cube l) :
    u.compareGuess l v xs (List.ofFn y) = decide (u.decode l v xs = some y) := by
  apply Bool.eq_iff_iff.mpr
  cases h : u.accept v xs <;> simp [compareGuess,decode,h,List.ofFn_injective.eq_iff]


namespace Uniform
variable {X : Type} {ι : X ↪ List Bool} {u : X → BlockInput} (H : Uniform ι u)
  {v j i a c z s : X → ℕ} {xs : X → Point}

include H

theorem read_time {n : X → ℕ} (hn : ComputableInPolyTime n ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary) (hx : ComputableInPolyTime xs ι encPoint) :
    ComputableInPolyTime (fun x => List.ofFn ((u x).read (n x) (a x) (xs x))) ι encPoint :=
  shortSlice_poly hn (const 0) (width_time H.q)
    (output_time H.q (value_time H.q (unary_add' H.size_time (unary_div' ha H.q))
      (unary_mod' ha H.q) hx))

theorem equation_time (hv : ComputableInPolyTime v ι encUnary)
    (hx : ComputableInPolyTime xs ι encPoint) :
    ComputableInPolyTime (fun x => (u x).equation (v x) (xs x)) ι encBool := by
  have p := fst ι encUnary
  have j := snd ι encUnary
  have t := fst (encProd ι encUnary) encUnary
  have r := snd (encProd ι encUnary) encUnary
  have read := value_time (H.q.comp p) j (const 0) (hx.comp p)
  have G := H.pull p
  have l := lhs_time H.q H.q_pos
    (H.grid_time hv (f := fun x => flag (u x).θ) (flag_time G.formula j))
    (B := fun x i => (u x).grid (v x) (slope (u x).θ i))
    (C := fun x i => (u x).grid (v x) (offsetValue (u x).q (u x).θ i))
    (Y := fun x i => value (u x).q i 0 (xs x))
    (G.grid_time (hv.comp p) (f := fun y => slope (u y.1).θ y.2)
      (slope_time (G.formula.comp t) t.snd' r))
    (G.grid_time (hv.comp p) (f := fun y => offsetValue (u y.1).q (u y.1).θ y.2)
      (offsetValue_time (G.q.comp t) (G.formula.comp t) t.snd' r)) read
  have rr := rhs_time H.q H.q_pos H.b H.m
    (x := fun x => pointArg (u x).q (u x).m (v x))
    (Y := fun x i => value (u x).q i 0 (xs x)) (G.point (hv.comp p) j) read
  exact decide_eq' (unary_mod' l H.q) (unary_mod' rr H.q)

theorem accept_time (hv : ComputableInPolyTime v ι encUnary)
    (hx : ComputableInPolyTime xs ι encPoint) :
    ComputableInPolyTime (fun x => (u x).accept (v x) (xs x)) ι encBool :=
  bool_and' (bool_and' (widthOK_time.comp H.formula)
    (degrees_time H.q H.q_pos H.s (unary_add' H.m H.w) (proofDegree_time H.b H.m) hx))
    (H.equation_time hv hx)

theorem bits_time (hx : ComputableInPolyTime xs ι encPoint) :
    ComputableInPolyTime (fun x => (u x).wordBits (xs x)) ι encPoint := by
  have p := fst ι encUnary
  unfold wordBits
  exact mapWithInput (unary_range' H.w) (decide_eq' (value_time (H.q.comp p)
    (unary_add' (unary_add' (const 3) (H.m.comp p)) (snd _ _)) (const 0) (hx.comp p)) (const 1))

theorem check_time {l : X → ℕ} {ys : X → Point} (hl : ComputableInPolyTime l ι encUnary)
    (hv : ComputableInPolyTime v ι encUnary)
    (hx : ComputableInPolyTime xs ι encPoint) (hy : ComputableInPolyTime ys ι encPoint) :
    ComputableInPolyTime (fun x => (u x).compareGuess (l x) (v x) (xs x) (ys x)) ι encBool :=
  bool_and' (H.accept_time hv hx)
    (decide_eq' (shortSlice_poly hl (const 0) H.w (H.bits_time hx)) hy)

end Uniform
end General.Compressed.ClauseField.BlockInput
