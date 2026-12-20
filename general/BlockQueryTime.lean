import BlockUniform

/-! No assumption that the supplied indices are in range. -/
namespace General.Compressed.ClauseField.BlockInput
open LineTest Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

namespace Uniform
variable {X : Type} {ι : X ↪ List Bool} {u : X → BlockInput} (H : Uniform ι u)
  {v j i a c z s : X → ℕ} {xs : X → Point}

include H

theorem node_time (hj : ComputableInPolyTime j ι encUnary) (hv : ComputableInPolyTime v ι encUnary)
    (hc : ComputableInPolyTime c ι encUnary) (ha : ComputableInPolyTime a ι encUnary) :
    ComputableInPolyTime (fun x => (u x).node (j x) (v x) (c x) (a x)) ι encUnary := by
  have p := fst ι encUnary
  have D := unary_add' (const 3) H.m
  have d := unary_sub.comp (hc.prod (const 1))
  have tag := decide_eq' hc (const 0)
  have f := H.grid_time hv
    (f := fun x r => (u x).lookup (lit (u x).θ (a x) r).1 (c x-1))
    ((H.pull p).location (lit_time (H.formula.comp p) (ha.comp p) (snd _ _)).fst' (d.comp p))
  have req := unary_add' (unary_mul' (unary_mul' hj H.R) H.w) (unary_sub.comp (ha.prod D))
  exact ComputableInPolyTime.ite (unary_le' D ha)
    (ComputableInPolyTime.ite tag (const 0) (H.location (unary_to_binary.comp req) d))
    (ComputableInPolyTime.ite (unary_le' (const 3) ha)
      (ComputableInPolyTime.ite tag ha (H.point hv d))
      (ComputableInPolyTime.ite tag (const 0) f))

theorem coord_time (hj : ComputableInPolyTime j ι encUnary) (hv : ComputableInPolyTime v ι encUnary)
    (hs : ComputableInPolyTime s ι encUnary) (hz : ComputableInPolyTime z ι encUnary)
    (hc : ComputableInPolyTime c ι encUnary) :
    ComputableInPolyTime (fun x => (u x).coord (j x) (v x) (s x) (z x) (c x)) ι encUnary := by
  have p := fst ι encUnary
  have t := unary_add' H.size_time hs
  have w := Residues.interp_time H.q H.q_pos H.size_time
    (u := fun x => (u x).node (j x) (v x) (c x))
    ((H.pull p).node_time (hj.comp p) (hv.comp p) (hc.comp p) (snd _ _)) t
  have l := Residues.product_time H.q H.q_pos H.size_time
    (f := fun x i => Residues.sub (u x).q ((u x).size+s x) i)
    (Residues.sub_time (H.q.comp p) (t.comp p) (snd _ _))
  exact unary_add' w (unary_mul' l (shift_time H.q H.q_pos
    (unary_add' H.m (const 1)) H.space hv hc hz))

theorem ask_time (hj : ComputableInPolyTime j ι encUnary) (hv : ComputableInPolyTime v ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary) :
    ComputableInPolyTime (fun x => (u x).ask (j x) (v x) (a x)) ι encUnary := by
  have p := fst ι encUnary
  exact number_time H.q H.q_pos (unary_add' H.m (const 1)) H.space
    (u := fun x => (u x).coord (j x) (v x) (a x / (u x).q) (a x % (u x).q))
    ((H.pull p).coord_time (hj.comp p) (hv.comp p)
      ((unary_div' ha H.q).comp p) ((unary_mod' ha H.q).comp p) (snd _ _))

end Uniform
end General.Compressed.ClauseField.BlockInput
