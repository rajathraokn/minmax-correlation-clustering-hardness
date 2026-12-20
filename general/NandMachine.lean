import NandChecks

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool}

theorem block_time {n : X → ℕ} {p : X → Pos} (hn : ComputableInPolyTime n ι encUnary)
    (hp : ComputableInPolyTime p ι encPos) :
    ComputableInPolyTime (fun x => equalityBlock (n x) (p x)) ι (encList encPos) := by
  have add (i : ℕ) := unary_add' hn (const i)
  have prev := unary_sub.comp (hn.prod (const 1))
  have nil : ComputableInPolyTime (fun _ : X => []) ι (encList encPos) := const _
  exact cons' hp (cons' (hp.fst'.prod hn) (cons' (hp.snd'.prod hn)
    (cons' ((add 1).prod (add 2)) (cons' ((add 3).prod (add 3))
    (cons' (prev.prod (add 4)) (cons' ((add 5).prod (add 5)) nil))))))

theorem checks_time {n k : X → ℕ} {ps : X → ℕ → Pos}
    (hn : ComputableInPolyTime n ι encUnary)
    (hp : ComputableInPolyTime (fun z : X × ℕ => ps z.1 z.2) (encProd ι encUnary) encPos)
    (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => checks (n x) (ps x) (k x)) ι (encList encPos) := by
  have row := block_time (unary_add' (hn.comp (fst ι encUnary))
    (unary_mul' (const 7) (snd ι encUnary))) hp
  exact (flatten encPos).comp (mapWithInput
    (f := fun x i => equalityBlock (n x+7*i) (ps x i))
    (list := fun x => List.range (k x)) (unary_range' hk) row)

theorem enforce_poly {c : X → NandCode} {k : X → ℕ} {ps : X → ℕ → Pos}
    (hc : ComputableInPolyTime c ι encNand)
    (hp : ComputableInPolyTime (fun z : X × ℕ => ps z.1 z.2) (encProd ι encUnary) encPos)
    (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => enforce (c x) (ps x) (k x)) ι encNand := by
  have n := unary_add' hc.fst' (length_list' hc.snd'.snd')
  have base := unary_add' n (const 2)
  have nil : ComputableInPolyTime (fun _ : X => []) ι (encList encPos) := const _
  have o := hc.snd'.fst'
  have init := (listAppend encPos).comp (hc.snd'.snd'.prod
    (cons' (o.prod o) (cons' (n.prod n) nil)))
  have out := unary_sub.comp ((unary_add' base (unary_mul' (const 7) hk)).prod (const 1))
  exact hc.fst'.prod (out.prod ((listAppend encPos).comp (init.prod (checks_time base hp hk))))

end General.Compressed.NandCode
