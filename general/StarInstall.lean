import StarPack

/-! The installed row decoder, with the packing obligation discharged. -/
namespace General.Compressed.StarGame
open Cslib.Complexity Cslib.Logic.PL

variable {m : CNF ℕ → ℕ} {T : ∀ φ, ViewTest (m φ)} {loss : CNF ℕ → ℝ}
    (W : Wiring T loss) (G : ∀ φ, StarGame (m φ)) (A C : ℕ) (symbol : CNF ℕ → ℕ)

def installed := W.install (fun φ => (G φ).inner (bitBudget A C φ) (symbol φ))

variable (φ : CNF ℕ) (fit : (G φ).reads * (G φ).bits ≤ bitBudget A C φ)

def star (fit : (G φ).reads * (G φ).bits ≤ bitBudget A C φ) :
    (installed W G A C symbol φ).Star (W.test φ) ℕ (Option (Cube (G φ).height))
      (Cube (G φ).bits) where
  center i e := (G φ).center (i,e.1.val) e.2.val
  nbr i v s := (G φ).neighbor i v s.val
  proj i v s := (G φ).project i v s.val
  value i e s := (G φ).output (i,e.1.val) e.2.val s.val
  encode := (G φ).extend _
  parse x := (G φ).part (List.ofFn x) 0
  inverse := (G φ).part_extend (le_trans
    (Nat.le_mul_of_pos_left _ (G φ).positive) fit)
  get _ _ x s := (G φ).part (List.ofFn x) s.val
  claim i e x := (G φ).projection (i,e.1.val) e.2.val 0 ((G φ).part (List.ofFn x) 0)
  query _ _ _ _ := rfl
  answer _ _ _ _ _ := rfl
  check i _ e x z h s := ((G φ).decode_iff (i,e.1.val) e.2.val
    ((G φ).part (List.ofFn x)) z).mp h s.val s.isLt

theorem packs : (star W G A C symbol φ fit).Packs ((G φ).reads * (G φ).bits) := by
  intro i _ e l c z good
  let g := G φ
  let p := (i,e.1.val)
  let r := e.2.val
  let x := pack (bitBudget A C φ) g.reads g.bits l
  have slice (s : ℕ) (hs : s < g.reads) :
      g.part (List.ofFn x) s = l ⟨s,hs⟩ := g.part_pack fit l ⟨s,hs⟩
  have valid (s : ℕ) (hs : s < g.reads) :
      g.projection p r s (g.part (List.ofFn x) s) = c ∧
        g.output p r s (g.part (List.ofFn x) s) = some z := by
    rw [slice s hs]
    exact good ⟨s,hs⟩
  refine ⟨x, pack_pad l, funext (fun s => slice s.val s.isLt), ?_⟩
  exact (g.decode_iff p r (g.part (List.ofFn x)) z).mpr fun s hs =>
    ⟨(valid s hs).1.trans (valid 0 g.positive).1.symm, (valid s hs).2⟩

end General.Compressed.StarGame
