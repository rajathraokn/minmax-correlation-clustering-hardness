import NandScan

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {n a q k i : X → ℕ}

theorem cursor_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary) (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => cursor (n x) (q x) (k x)) ι encUnary :=
  unary_add' (unary_add' hn (unary_mul' (const 3) hq))
    (unary_mul' (unary_mul' (columnCost_time hq) hq) hk)

theorem reg_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary) (hk : ComputableInPolyTime k ι encUnary)
    (hi : ComputableInPolyTime i ι encUnary) :
    ComputableInPolyTime (fun x => reg (n x) (q x) (k x) (i x)) ι encUnary :=
  ComputableInPolyTime.ite (decide_eq' hk (const 0)) (portAt_time hn (const 0) hi)
    (outlet_time (cursor_time hn hq (unary_sub.comp (hk.prod (const 1)))) hq hi)

theorem scan_time {base : X → ℕ → ℕ} {T : X → ℕ → ℕ → ℕ → ℕ}
    (hn : ComputableInPolyTime n ι encUnary) (hq : ComputableInPolyTime q ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary)
    (hb : ComputableInPolyTime (fun z : X × ℕ => base z.1 z.2) (encProd ι encUnary) encUnary)
    (hT : ComputableInPolyTime (fun z : (X × ℕ) × Pos => T z.1.1 z.1.2 z.2.1 z.2.2)
      (encProd (encProd ι encUnary) encPos) encUnary) (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => scan (n x) (q x) (a x) (base x) (T x) (k x)) ι
      (encList encPos) := by
  have b := fst ι encUnary
  have j := snd ι encUnary
  have p := fst (encProd ι encUnary) encUnary
  have w := snd (encProd ι encUnary) encUnary
  have initial := bank_time hn (const 0) (base := fun _ _ => 0) (const 0)
    (f := fun x i _ => decide (i = a x))
    (decide_eq' (snd ι encPos).fst' (ha.comp (fst ι encPos))) hq
  have g := layer_time (cursor_time (hn.comp b) (hq.comp b) j) (hq.comp b) hb
    (s := fun z : X × ℕ => reg (n z.1) (q z.1) z.2)
    (T := fun z : X × ℕ => T z.1 z.2)
    (reg_time (hn.comp p.fst') (hq.comp p.fst') p.snd' w) hT (hq.comp b)
  exact (listAppend encPos).comp (initial.prod ((flatten encPos).comp (mapWithInput
    (f := fun x j => layer (cursor (n x) (q x) j) (q x) (base x j)
      (reg (n x) (q x) j) (T x j) (q x)) (unary_range' hk) g)))

end General.Compressed.NandCode
