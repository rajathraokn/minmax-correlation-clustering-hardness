import NandBank

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {n a q k : X → ℕ}

theorem lookup_time {f : X → ℕ → Bool}
    (hn : ComputableInPolyTime n ι encUnary) (ha : ComputableInPolyTime a ι encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2) (encProd ι encUnary) encBool)
    (hq : ComputableInPolyTime q ι encUnary) :
    ComputableInPolyTime (fun x => lookup (n x) (a x) (f x) (q x)) ι (encList encPos) := by
  have p := fst ι encUnary
  have j := snd ι encUnary
  have r := unary_sub.comp ((unary_sub.comp ((hq.comp p).prod (const 1))).prod j)
  have init := seed_time hn (hf.comp (id'.prod hq))
  have s := select_time
    (unary_add' (unary_add' (hn.comp p) (const 3)) (unary_mul' (const 3) j))
    (unary_add' r (ha.comp p)) (hf.comp (p.prod r))
  exact (listAppend encPos).comp (init.prod ((flatten encPos).comp (mapWithInput
    (f := fun x j => select (n x+3+3*j) (q x-1-j+a x) (f x (q x-1-j)))
    (unary_range' hq) s)))

variable {base : X → ℕ → ℕ} {f : X → ℕ → ℕ → Bool}

theorem bank_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary)
    (hb : ComputableInPolyTime (fun z : X × ℕ => base z.1 z.2) (encProd ι encUnary) encUnary)
    (hf : ComputableInPolyTime (fun z : X × Pos => f z.1 z.2.1 z.2.2)
      (encProd ι encPos) encBool)
    (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => bank (n x) (q x) (base x) (f x) (k x)) ι (encList encPos) := by
  have p := fst ι encUnary
  have r := fst (encProd ι encUnary) encUnary
  have stride := unary_add' (const 3) (unary_mul' (const 3) hq)
  have s := lookup_time (unary_add' (hn.comp p) (unary_mul' (stride.comp p) (snd ι encUnary)))
    hb (f := fun z : X × ℕ => f z.1 z.2) (hf.comp (r.fst'.prod (r.snd'.prod (snd _ _)))) (hq.comp p)
  exact (flatten encPos).comp (mapWithInput
    (f := fun x j => lookup (n x+(3+3*q x)*j) (base x j) (f x j) (q x))
    (unary_range' hk) s)

theorem install_time {c : X → NandCode} (hc : ComputableInPolyTime c ι encNand)
    (hq : ComputableInPolyTime q ι encUnary)
    (hb : ComputableInPolyTime (fun z : X × ℕ => base z.1 z.2) (encProd ι encUnary) encUnary)
    (hf : ComputableInPolyTime (fun z : X × Pos => f z.1 z.2.1 z.2.2)
      (encProd ι encPos) encBool)
    (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => install (c x) (q x) (base x) (f x) (k x)) ι encNand := by
  have n := unary_add' hc.fst' (length_list' hc.snd'.snd')
  exact hc.fst'.prod (hc.snd'.fst'.prod ((listAppend encPos).comp
    (hc.snd'.snd'.prod (bank_time (base := base) (f := f) n hq hb hf hk))))

theorem portAt_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary) (ha : ComputableInPolyTime a ι encUnary) :
    ComputableInPolyTime (fun x => portAt (n x) (q x) (a x)) ι encUnary :=
  unary_sub.comp ((unary_add' hn (unary_mul' (unary_add' (const 3) (unary_mul' (const 3) hq))
    (unary_add' ha (const 1)))).prod (const 1))

end General.Compressed.NandCode
