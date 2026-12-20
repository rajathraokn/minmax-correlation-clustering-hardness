import TreeMachine
import Canon

/-! Batch all query words in a single uniform computation. Duplicates
and their order are immaterial for the final union of tests. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

def treeBatch (b m : ℕ) (queries : List Bits) :=
  queries.flatMap (treeMachine b m)

theorem treeBatch_poly {α : Type} {ι : α ↪ List Bool} {N m : α → ℕ} {Q : α → List Bits}
    (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime m ι encUnary)
    (queries : ComputableInPolyTime Q ι (encList encBits))
    (pos : ∀ x, 2 ≤ N x) (small : ∀ x, m x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => treeBatch (scale (N x)) (m x) (Q x)) ι
      (encList (encList encBits)) :=
  flatMapWithInput (f := fun x => treeMachine (scale (N x)) (m x)) queries
    (treeMachine_poly (size.comp (fst ι encBits)) (dim.comp (fst ι encBits)) (snd ι encBits)
      (fun p => pos p.1) (fun p => small p.1))

variable {m : ℕ} {Q : Finset (Word m)} {L : List Bits}

theorem mem_treeBatch (b : ℕ)
    (mem : ∀ a, a ∈ L ↔ ∃ X ∈ Q, wordKey X = a) (k : List Bits) :
    k ∈ treeBatch b m L ↔ ∃ t ∈ Q.biUnion (treeTests b), testKey t = k := by
  have one (X : Word m) :
      k ∈ treeMachine b m (wordKey X) ↔ ∃ t ∈ treeTests b X, testKey t = k := by
    rw [← List.mem_toFinset,treeMachine_tests,Finset.mem_image]
  rw [treeBatch,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,hk⟩
    obtain ⟨X,hx,rfl⟩ := (mem a).mp ha
    obtain ⟨t,ht,eq⟩ := (one X).mp hk
    exact ⟨t,Finset.mem_biUnion.mpr ⟨X,hx,ht⟩,eq⟩
  · rintro ⟨t,ht,eq⟩
    obtain ⟨X,hx,ht⟩ := Finset.mem_biUnion.mp ht
    exact ⟨_,(mem _).mpr ⟨X,hx,rfl⟩,(one X).mpr ⟨t,ht,eq⟩⟩

theorem treeBatch_canon (b : ℕ) (mem : ∀ a, a ∈ L ↔ ∃ X ∈ Q, wordKey X = a) :
    canon (treeBatch b m L) = (testList (Q.biUnion (treeTests b))).map testKey :=
  canon_eq (mem_treeBatch b mem)

end General.Compressed
