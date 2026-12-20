import NandLayer

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {n a q k : X → ℕ}

theorem outlet_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary) (ha : ComputableInPolyTime a ι encUnary) :
    ComputableInPolyTime (fun x => outlet (n x) (q x) (a x)) ι encUnary :=
  unary_sub.comp ((unary_add' hn (unary_mul' (columnCost_time hq)
    (unary_add' ha (const 1)))).prod (const 1))

theorem layer_time {s : X → ℕ → ℕ} {T : X → ℕ → ℕ → ℕ}
    (hn : ComputableInPolyTime n ι encUnary) (hq : ComputableInPolyTime q ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary)
    (hs : ComputableInPolyTime (fun z : X × ℕ => s z.1 z.2) (encProd ι encUnary) encUnary)
    (hT : ComputableInPolyTime (fun z : X × Pos => T z.1 z.2.1 z.2.2)
      (encProd ι encPos) encUnary) (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => layer (n x) (q x) (a x) (s x) (T x) (k x)) ι
      (encList encPos) := by
  have b := fst ι encUnary
  have j := snd ι encUnary
  have p := fst (encProd ι encUnary) encPos
  have w := snd (encProd ι encUnary) encPos
  have r := fst (encProd ι encUnary) encUnary
  have next := hT.comp (p.fst'.prod (w.fst'.prod (unary_mod' w.snd' (hq.comp p.fst'))))
  have g := column_time
    (unary_add' (hn.comp b) (unary_mul' ((columnCost_time hq).comp b) j))
    (hq.comp b) (ha.comp b) (s := fun x : X × ℕ => s x.1)
    (hs.comp (r.fst'.prod (snd _ _)))
    (f := fun z : X × ℕ => fun u v => decide (z.2 = T z.1 u (v%q z.1)))
    (decide_eq' p.snd' next)
  exact (flatten encPos).comp (mapWithInput
    (f := fun x i => column (n x+columnCost (q x)*i) (q x) (a x) (s x)
      (fun u v => decide (i = T x u (v%q x)))) (unary_range' hk) g)

end General.Compressed.NandCode
