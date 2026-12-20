import Cascade
import Envelope
import Lists

namespace General.Compressed
open Cslib.PCP.Encoded

variable {b m : ℕ}

abbrev Instance (m : ℕ) := Graph (Cube m → Cube m)
abbrev Link (m : ℕ) := Edge (Cube m → Cube m)

def complement (e : Link m) (Y : Finset (Cube m)) := (pull e.constraint Y)ᶜ

/-- All tables can share a single collection of queries. Empty pins and
a separator for the empty list suffice even at isolated vertices. -/
def queries (G : Instance m) (b : ℕ) :=
  targets b m ∪ G.edges.toFinset.biUnion fun e => (targets b m).image (complement e)

def cap (b : ℕ) := (b+1)^(8*(b+1)^2)
def total (b m M : ℕ) := cap b + (M+1)*cap b*(b+1)^(2*(b+1)*m)

theorem queries_card (G : Instance m) (b : ℕ) (h : (targets b m).card ≤ cap b) :
    (queries G b).card ≤ (G.edges.length+1)*cap b := by
  unfold queries
  rw [Nat.add_mul,one_mul,Nat.add_comm]
  exact (Finset.card_union_le ..).trans (Nat.add_le_add h
    ((Finset.card_biUnion_le_card_mul _ _ (cap b) (fun _ _ => Finset.card_image_le.trans h)).trans
      (Nat.mul_le_mul_right _ (List.toFinset_card_le _))))

def Covers (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  ∀ A : Finset (Cube m) → Prop, ¬ A ∅ → (∀ t ∈ T, Pass A t) →
    ∃ L : Finset (Cube m), L.card ≤ b*b ∧ ∀ X ∈ queries G b, A X → ¬ Disjoint X L

theorem system (G : Instance m) (hb : 1 ≤ b) (hm : m ≤ b) :
    ∃ T : Finset (Probe (Cube m) b), T.card ≤ total b m G.edges.length ∧
      (∀ t ∈ T, Legal t) ∧ Covers G T := by
  obtain ⟨leg,ru,_,tc,yc⟩ := cascade b m
  have capB := budget_le hb hm
  obtain ⟨T,sz,ok,cover⟩ := table_list hb (cube_card m).le (queries G b)
  refine ⟨probes b m ∪ T,?_,?_,?_⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (tc.trans capB)
      (sz.trans (Nat.mul_le_mul_right _ (queries_card G b (yc.trans capB)))))
  · intro t h
    exact (Finset.mem_union.mp h).elim (leg t) (ok t)
  intro A h0 hw
  exact cover A h0 (ru A h0 (fun t h => hw t (Finset.mem_union_left _ h)))
    fun t h => hw t (Finset.mem_union_right _ h)

theorem meet {G : Instance m} {e : Link m} (he : e ∈ G.edges)
    {A B : Finset (Cube m) → Prop} {L R : Finset (Cube m)}
    (hl : L.card ≤ b*b) (hr : R.card ≤ b*b)
    (left : ∀ X ∈ queries G b, A X → ¬ Disjoint X L)
    (right : ∀ X ∈ queries G b, B X → ¬ Disjoint X R)
    (eq : ∀ Y ∈ targets b m, A (complement e Y) ∨ B Y) :
    ¬ Disjoint (L.image e.constraint) R := by
  intro dis
  obtain ⟨Y,hy,sub,away⟩ := (cascade b m).2.2.1 _ _ (Finset.card_image_le.trans hl) hr dis
  rcases eq Y hy with a|a
  · apply left (complement e Y) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨e,List.mem_toFinset.mpr he,Finset.mem_image_of_mem _ hy⟩)) a
    exact Finset.disjoint_left.mpr fun _ hx hx' =>
      Finset.mem_compl.mp hx (mem_pull.mpr (sub (Finset.mem_image_of_mem _ hx')))
  exact right _ (Finset.mem_union_left _ hy) a away.symm

end General.Compressed
