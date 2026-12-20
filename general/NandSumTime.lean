import NandSum

namespace General.Compressed.NandCode
open Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {n q k x : X → ℕ} {r z w : X → ℕ → ℕ}

theorem sum_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary) (hk : ComputableInPolyTime k ι encUnary)
    (hr : ComputableInPolyTime (fun u : X × ℕ => r u.1 u.2) (encProd ι encUnary) encUnary)
    (hz : ComputableInPolyTime (fun u : X × ℕ => z u.1 u.2) (encProd ι encUnary) encUnary)
    (hw : ComputableInPolyTime (fun u : X × ℕ => w u.1 u.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun u => scan (n u) (q u) 0 (fun j => address (q u) (r u j) (z u j))
      (addTerm (q u) (w u)) (k u)) ι (encList encPos) := by
  have b := hq.comp (fst ι encUnary)
  have p := fst (encProd ι encUnary) encPos
  have a := snd (encProd ι encUnary) encPos
  have m := b.comp p
  have t := Residues.mul_time m a.snd' (hw.comp p)
  exact scan_time hn hq (const 0) (base := fun u j => address (q u) (r u j) (z u j))
    (unary_mul' b (unary_add' hz (unary_mul' b hr)))
    (T := fun u => addTerm (q u) (w u)) (unary_mod' (unary_add' a.fst' t) m) hk

theorem interp_time (hn : ComputableInPolyTime n ι encUnary)
    (hq : ComputableInPolyTime q ι encUnary) (pos : ∀ a, 0 < q a)
    (hk : ComputableInPolyTime k ι encUnary)
    (hr : ComputableInPolyTime (fun u : X × ℕ => r u.1 u.2) (encProd ι encUnary) encUnary)
    (hz : ComputableInPolyTime (fun u : X × ℕ => z u.1 u.2) (encProd ι encUnary) encUnary)
    (hx : ComputableInPolyTime x ι encUnary) :
    ComputableInPolyTime (fun u => scan (n u) (q u) 0 (fun j => address (q u) (r u j) (z u j))
      (addTerm (q u) (fun j => Residues.basis (q u) (k u) j (x u))) (k u)) ι (encList encPos) := by
  have b := fst ι encUnary
  exact sum_time hn hq hk (r := r) (z := z) hr hz
    (w := fun u j => Residues.basis (q u) (k u) j (x u))
    (Residues.basis_time (hq.comp b) (fun a => pos a.1) (hk.comp b) (snd ι encUnary) (hx.comp b))

end General.Compressed.NandCode
