import CoinBound
import StarProof

/-! Regularize two finite sampling steps by modular reads. A row may
specify the center with multiplicity. For each fixed center the ordered
list of neighbors, including multiplicities, is independent of the slot. -/
namespace General.Compressed

structure StarShape {m : ℕ} (G : StarGame m) where
  count : Pos → ℕ
  degree : Pos → ℕ
  rows : ∀ p, 0 < count p ∧ count p ≤ G.coins
  edges : ∀ p, 0 < degree p ∧ degree p ≤ G.reads

namespace StarShape
open Sampling
variable {m : ℕ} {G : StarGame m} (H : StarShape G)

def row (p : Pos) (r : ℕ) := r % H.count p
def port (p : Pos) (r s : ℕ) := s % H.degree (p.1, G.center p (H.row p r))

def expand (t : ℕ) (ht : 0 < t) : StarGame m where
  coins := Sampling.budget t G.coins
  reads := Sampling.budget t G.reads
  positive := budget_pos ht G.positive
  bits := G.bits
  height := G.height
  center p r := G.center p (H.row p r)
  neighbor i v s := G.neighbor i v (s % H.degree (i,v))
  project i v s := G.project i v (s % H.degree (i,v))
  value p r s := G.value p (H.row p r) (H.port p r s)

variable (T : ViewTest m) (ok : ℕ → Point → Bool)

def Complete : Prop :=
  ∀ i < T.tapes, ∀ y : Decoder.ValidView m ok i,
    ∃ (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height),
    ∀ j < T.slots, ∀ r < H.count (i,j), ∀ s < H.degree (i,G.center (i,j) r),
      let a := l (G.query (i,j) r s)
      G.projection (i,j) r s a = some (f (G.center (i,j) r)) ∧
        G.value (i,j) r s a = some (T.answer i j y.val)

def Sound (L : ℕ) (δ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height),
    ∃ S : Finset (Decoder.ValidView m ok i), S.card ≤ L ∧
      ideal (fun j : Fin T.slots => H.count (i,j.val))
        (fun j r => H.degree (i,G.center (i,j.val) r.val))
        (fun j r s => G.cost T ok l f S j.val r.val s.val) ≤ δ

theorem yes {t : ℕ} (ht : 0 < t) (h : H.Complete T ok) :
    (H.expand t ht).Complete T ok := by
  intro i hi y
  obtain ⟨l,f,hf⟩ := h i hi y
  refine ⟨l,f,fun j hj r _ s _ => ?_⟩
  exact hf j hj _ (Nat.mod_lt r (H.rows _).1) _ (Nat.mod_lt s (H.edges _).1)

theorem no {L t : ℕ} (ht : 0 < t) (slots : 0 < T.slots)
    (h : H.Sound T ok L (1 / (8 * (t : ℝ)^2))) :
    (H.expand t ht).Sound T ok L (1 / (4 * (t : ℝ)^2)) := by
  intro i hi l f
  obtain ⟨S,hs,hb⟩ := h i hi l f
  refine ⟨S,hs,?_⟩
  exact rectangle slots ht (fun j => H.count (i,j.val))
    (fun j r => H.degree (i,G.center (i,j.val) r.val))
    (fun j => (H.rows _).1) (fun j r => (H.edges _).1)
    (fun j => (H.rows _).2) (fun j r => (H.edges _).2)
    (fun j r s => G.cost T ok l f S j.val r.val s.val)
    (fun _ _ _ => by simp only [StarGame.cost,Decoder.miss]; split_ifs <;> norm_num) hb

end StarShape
end General.Compressed
