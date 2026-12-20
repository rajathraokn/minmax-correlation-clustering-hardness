import NandColumn

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {n a q : X → ℕ}

theorem accumulate_time {p : X → Pos} (hn : ComputableInPolyTime n ι encUnary)
    (hp : ComputableInPolyTime p ι encPos) :
    ComputableInPolyTime (fun x => accumulate (n x) (p x)) ι (encList encPos) := by
  have b := unary_sub.comp (hn.prod (const 1))
  exact cons' (b.prod b) (cons' hp (cons' (hn.prod (unary_add' hn (const 1))) (const [])))

theorem dot_time {p : X → ℕ → Pos} (hn : ComputableInPolyTime n ι encUnary)
    (hp : ComputableInPolyTime (fun z : X × ℕ => p z.1 z.2) (encProd ι encUnary) encPos)
    (hq : ComputableInPolyTime q ι encUnary) :
    ComputableInPolyTime (fun x => dot (n x) (p x) (q x)) ι (encList encPos) := by
  have b := fst ι encUnary
  have gate := accumulate_time
    (unary_add' (unary_add' (hn.comp b) (const 3)) (unary_mul' (const 3) (snd ι encUnary))) hp
  exact (listAppend encPos).comp ((seed_time hn (const false)).prod
    ((flatten encPos).comp (mapWithInput
      (f := fun x j => accumulate (n x+3+3*j) (p x j)) (unary_range' hq) gate)))

theorem columnCost_time (hq : ComputableInPolyTime q ι encUnary) :
    ComputableInPolyTime (fun x => columnCost (q x)) ι encUnary := by
  have stride := unary_add' (const 3) (unary_mul' (const 3) hq)
  exact unary_add' (unary_mul' stride hq) stride

theorem column_time {s : X → ℕ → ℕ} {f : X → ℕ → ℕ → Bool}
    (hn : ComputableInPolyTime n ι encUnary) (hq : ComputableInPolyTime q ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary)
    (hs : ComputableInPolyTime (fun z : X × ℕ => s z.1 z.2) (encProd ι encUnary) encUnary)
    (hf : ComputableInPolyTime (fun z : X × Pos => f z.1 z.2.1 z.2.2)
      (encProd ι encPos) encBool) :
    ComputableInPolyTime (fun x => column (n x) (q x) (a x) (s x) (f x)) ι (encList encPos) := by
  have b := fst ι encUnary
  have stride := unary_add' (const 3) (unary_mul' (const 3) hq)
  have old := bank_time hn hq (base := fun x _ => a x) (ha.comp b) (f := f) hf hq
  have port := portAt_time (hn.comp b) (hq.comp b) (snd ι encUnary)
  exact (listAppend encPos).comp (old.prod (dot_time (unary_add' hn (unary_mul' stride hq))
    (p := fun x i => (s x i,portAt (n x) (q x) i)) (hs.prod port) hq))

end General.Compressed.NandCode
