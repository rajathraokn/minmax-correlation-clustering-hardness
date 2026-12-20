import NandSentinel

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

theorem sentinel_time {X : Type} {ι : X ↪ List Bool} {n a q k : X → ℕ}
    {base : X → ℕ → ℕ} {T : X → ℕ → ℕ → ℕ → ℕ}
    (hn : ComputableInPolyTime n ι encUnary) (hq : ComputableInPolyTime q ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary)
    (hb : ComputableInPolyTime (fun z : X × ℕ => base z.1 z.2) (encProd ι encUnary) encUnary)
    (hT : ComputableInPolyTime (fun z : (X × ℕ) × Pos => T z.1.1 z.1.2 z.2.1 z.2.2)
      (encProd (encProd ι encUnary) encPos) encUnary) (hk : ComputableInPolyTime k ι encUnary) :
    ComputableInPolyTime (fun x => sentinel (n x) (q x) (a x) (base x) (T x) (k x)) ι
      encNand := by
  have p := fst (encProd ι encUnary) encPos
  have b := snd (encProd ι encUnary) encPos
  have u := unary_add' hn (const 1)
  have v := unary_add' hq (const 1)
  have t := hT.comp (p.prod (b.fst'.prod (unary_mod' b.snd' (hq.comp p.fst'))))
  have g := scan_time u v ha (base := base) hb (T := fun x => advance (q x) (T x)) t hk
  exact hn.prod ((reg_time u v hk (const 0)).prod (cons' (const (0,0)) g))

end General.Compressed.NandCode
