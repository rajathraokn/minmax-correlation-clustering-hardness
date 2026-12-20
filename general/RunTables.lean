import OrderedRun
import TreeRun

namespace General.Compressed

variable {b m N : ℕ}

def treeTests (b : ℕ) (X : Word m) : Finset (Probe (Cube m) b) :=
  (treeRun b m (bits X)).toFinset

theorem treeTests_ok (hb : 1 ≤ b) (X : Word m) :
    (treeTests b X).card ≤ (b+1)^(2*(b+1)*m) ∧
    (∀ t ∈ treeTests b X, Legal t) ∧
    ∀ A : Word m → Prop, (∀ t ∈ treeTests b X, Pass A t) → A X →
      ∃ Y, Y ⊆ X ∧ Y.card ≤ b ∧ A Y := by
  have sz : (bits X).length ≤ 2^m := by
    rw [bits,ordered_length,← cube_card]
    exact Finset.card_le_univ _
  obtain ⟨len,leg,go⟩ := treeRun_spec hb (bits X) ordered_nd sz
  refine ⟨(List.toFinset_card_le _).trans ((Nat.le_succ _).trans len),
    fun t ht => leg t (List.mem_toFinset.mp ht),?_⟩
  rw [bits_set] at go
  intro A pass active
  apply go A _ active
  intro t ht h
  obtain ⟨i,hi⟩ := pass t (List.mem_toFinset.mpr ht)
  exact ⟨i,hi.mpr h⟩

def runTables (b : ℕ) (G : Instance m) :=
  probes b m ∪ (queries G b).biUnion (treeTests b)

/-- A finite transversal is used only in the proof. Computing the tests
does not enumerate all subsets of the cube. -/
theorem run_covers (hb : 1 ≤ b) (G : Instance m) : Covers G (runTables b G) := by
  classical
  intro A hA pass
  have pack := (cascade b m).2.1 A hA (fun t ht => pass t (Finset.mem_union_left _ ht))
  let I := Finset.univ.filter fun Y : Word m => Y.card ≤ b ∧ A Y
  have mem (Y) : Y ∈ I ↔ Y.card ≤ b ∧ A Y := by simp [I]
  have ne (Y) (h : Y ∈ I) : Y.Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    rintro rfl
    exact hA ((mem _).mp h).2
  obtain ⟨L, hl, meets⟩ := hit (b := b) I id (fun Y h => ((mem Y).mp h).1) ne
    (fun s hs => pack s (fun j => ((mem _).mp (hs j)).1) (fun j => ((mem _).mp (hs j)).2))
  refine ⟨L, hl, ?_⟩
  intro X hx active dis
  obtain ⟨Y,sub,sz,act⟩ := (treeTests_ok hb X).2.2 A
    (fun t ht => pass t (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨X,hx,ht⟩))) active
  exact meets Y ((mem Y).mpr ⟨sz,act⟩) (dis.mono_left sub)

theorem run_ready (hN : 2 ≤ N) (hm : m ≤ scale N) (G : Instance m) :
    Ready N G (runTables (scale N) G) := by
  have hb := scale_pos hN
  obtain ⟨leg,_,_,tc,yc⟩ := cascade (scale N) m
  have capB := budget_le hb hm
  refine ⟨?_,?_,run_covers hb G⟩
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add (tc.trans capB)
      ((Finset.card_biUnion_le_card_mul _ _ _ (fun X _ => (treeTests_ok hb X).1)).trans
        (Nat.mul_le_mul_right _ (queries_card G _ (yc.trans capB)))))
  intro t ht
  rcases Finset.mem_union.mp ht with h|h
  · exact leg t h
  obtain ⟨X,_,hx⟩ := Finset.mem_biUnion.mp h
  exact (treeTests_ok hb X).2.1 t hx

end General.Compressed
