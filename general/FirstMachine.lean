import FirstPairs

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool}

theorem shift_time {n : X → ℕ} {c : X → NandCode} (hn : ComputableInPolyTime n ι encUnary)
    (hc : ComputableInPolyTime c ι encNand) :
    ComputableInPolyTime (fun x => shift (n x) (c x)) ι encNand := by
  have p := hn.comp (fst ι encPos)
  have g := snd ι encPos
  exact (unary_add' hn hc.fst').prod ((unary_add' hn hc.snd'.fst').prod
    (mapWithInput (f := fun x a => (n x+a.1,n x+a.2)) (list := fun x => (c x).2.2)
      hc.snd'.snd' ((unary_add' p g.fst').prod (unary_add' p g.snd'))))

theorem first_time {c : X → NandCode} {s R w m : X → ℕ} {port : X → ℕ → ℕ → ℕ}
    (hc : ComputableInPolyTime c ι encNand)
    (hs : ComputableInPolyTime s ι encUnary) (hr : ComputableInPolyTime R ι encUnary)
    (hw : ComputableInPolyTime w ι encUnary) (hm : ComputableInPolyTime m ι encUnary)
    (hp : ComputableInPolyTime (fun z : X × Pos => port z.1 z.2.1 z.2.2)
      (encProd ι encPos) encUnary) :
    ComputableInPolyTime (fun x => firstCheck (c x) (s x) (R x) (w x) (m x) (port x))
      ι encNand := by
  have n := unary_sub.comp ((unary_mul' (unary_add' (unary_mul' hs hr) hm) hw).prod hm)
  have b := unary_min.comp (hw.prod hm)
  have f := fst ι encUnary
  have i := snd ι encUnary
  have j := unary_div' i (b.comp f)
  have a := unary_mod' i (b.comp f)
  have v := unary_add' (unary_mul' (unary_mul' j (hr.comp f)) (hw.comp f)) a
  exact enforce_poly (ps := fun x => firstPair (offset (s x) (R x) (w x) (m x))
    (R x) (w x) (m x) (port x)) (shift_time n hc)
    (v.prod (unary_add' (n.comp f) (hp.comp (f.prod (j.prod a))))) (unary_mul' hs b)

end General.Compressed.NandCode
