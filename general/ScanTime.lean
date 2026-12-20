import ScanInstance

/-! Polynomial time in the source, including arbitrary unary instruction
indices. The program can request the same coefficient at many positions. -/
namespace General.Compressed.ClauseField.Scan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

structure Uniform {X : Type} (ι : X ↪ List Bool) (u : X → Data) : Prop where
  q : ComputableInPolyTime (fun x => (u x).q) ι encUnary
  pos : ∀ x, 0 < (u x).q
  s : ComputableInPolyTime (fun x => (u x).s) ι encUnary
  m : ComputableInPolyTime (fun x => (u x).m) ι encUnary
  d : ComputableInPolyTime (fun x => (u x).d) ι encUnary
  seed : ComputableInPolyTime (fun x => (u x).seed) ι encUnary
  B : ComputableInPolyTime (fun z : X × ℕ => (u z.1).B z.2) (encProd ι encUnary) encUnary
  C : ComputableInPolyTime (fun z : X × ℕ => (u z.1).C z.2) (encProd ι encUnary) encUnary
  D : ComputableInPolyTime (fun z : X × ℕ => (u z.1).D z.2) (encProd ι encUnary) encUnary

namespace Uniform
variable {X Y : Type} {ι : X ↪ List Bool} {κ : Y ↪ List Bool} {u : X → Data}
  (h : Uniform ι u) {i r j a b : Y → ℕ} {f : Y → X}
include h

theorem length_time : ComputableInPolyTime (fun x => (u x).length) ι encUnary :=
  unary_mul' (unary_add' h.q (const 2))
    (unary_add' (unary_mul' (unary_add' h.s (const 1)) h.q) (const 1))

theorem initial_time {ok : X → Bool} (hok : ComputableInPolyTime ok ι encBool) :
    ComputableInPolyTime (fun x => initial (u x).q (u x).seed (ok x)) ι encUnary :=
  ComputableInPolyTime.ite hok (unary_mod' h.seed h.q) h.q

theorem cell_time (p : ComputableInPolyTime f κ ι)
    (hr : ComputableInPolyTime r κ encUnary) (hj : ComputableInPolyTime j κ encUnary) :
    ComputableInPolyTime (fun y => (u (f y)).cell (r y) (j y)) κ encPos := by
  have q := h.q.comp p
  have t := unary_sub.comp (hr.prod (const 1))
  have l := unary_div' t q
  have z := ComputableInPolyTime.ite (decide_eq' hj q) (unary_mod' t q) hj
  exact ComputableInPolyTime.ite (decide_eq' hr (const 0)) (hj.prod (const 0))
    (ComputableInPolyTime.ite (decide_eq' l (h.s.comp p)) (z.prod (const 0))
      ((unary_add' (unary_add' (const 3) (h.m.comp p)) l).prod z))

theorem addr_time (p : ComputableInPolyTime f κ ι)
    (hi : ComputableInPolyTime i κ encUnary) :
    ComputableInPolyTime (fun y => addr (u (f y)).q (u (f y)).cell (i y)) κ encUnary := by
  have q := h.q.comp p
  have stride := unary_add' q (const 2)
  have c := h.cell_time p (unary_div' hi stride) (unary_mod' hi stride)
  exact unary_mul' q (unary_add' (unary_mod' c.snd' q) (unary_mul' q (unary_mod' c.fst' q)))

theorem residual_time (p : ComputableInPolyTime f κ ι)
    (hj : ComputableInPolyTime j κ encUnary) (ha : ComputableInPolyTime a κ encUnary)
    (hb : ComputableInPolyTime b κ encUnary) :
    ComputableInPolyTime (fun y =>
      let v := u (f y)
      residualOp v.q v.m v.B v.C v.D (j y) (a y) (b y)) κ encUnary := by
  have z := p.prod hj
  have D := h.D.comp (p.prod (unary_sub.comp (hj.prod (const 3))))
  exact ComputableInPolyTime.ite (unary_le' hj (const 2))
    (unary_mul' ha (unary_add' (unary_mul' (h.B.comp z) hb) (h.C.comp z)))
    (ComputableInPolyTime.ite (unary_le' (unary_add' hj (const 1))
      (unary_add' (const 3) (h.m.comp p)))
        (Residues.sub_time (h.q.comp p) ha (unary_mul' D hb)) ha)

theorem ops_time (p : ComputableInPolyTime f κ ι)
    (hr : ComputableInPolyTime r κ encUnary) (hj : ComputableInPolyTime j κ encUnary)
    (ha : ComputableInPolyTime a κ encUnary) (hb : ComputableInPolyTime b κ encUnary) :
    ComputableInPolyTime (fun y => (u (f y)).ops (r y) (j y) (a y) (b y)) κ encUnary := by
  have q := h.q.comp p
  have d := h.d.comp p
  have t := unary_sub.comp (hr.prod (const 1))
  have col := decide_eq' (unary_div' t q) (h.s.comp p)
  have n := unary_add' (ComputableInPolyTime.ite col
    (unary_mul' d (unary_add' (const 3) (h.m.comp p))) d) (const 1)
  have w := Residues.basis_time q (fun y => h.pos (f y)) n hj (unary_mod' t q)
  exact ComputableInPolyTime.ite (decide_eq' hr (const 0)) (h.residual_time p hj ha hb)
    (ComputableInPolyTime.ite (decide_eq' hj q) (Residues.sub_time q ha hb)
      (ComputableInPolyTime.ite (unary_le' (unary_add' hj (const 1)) n)
        (unary_add' ha (Residues.mul_time q hb w)) ha))

theorem step_time (p : ComputableInPolyTime f κ ι)
    (hi : ComputableInPolyTime i κ encUnary) (ha : ComputableInPolyTime a κ encUnary)
    (hb : ComputableInPolyTime b κ encUnary) :
    ComputableInPolyTime (fun y => step (u (f y)).q (u (f y)).ops (i y) (a y) (b y))
      κ encUnary := by
  have q := h.q.comp p
  have stride := unary_add' q (const 2)
  have j := unary_mod' hi stride
  have op := h.ops_time p (unary_div' hi stride) j ha hb
  exact ComputableInPolyTime.ite (decide_eq' ha q) q
    (ComputableInPolyTime.ite (decide_eq' j (unary_add' q (const 1)))
      (ComputableInPolyTime.ite (decide_eq' ha (const 0)) (const 0) q) (unary_mod' op q))

end Uniform


end General.Compressed.ClauseField.Scan
