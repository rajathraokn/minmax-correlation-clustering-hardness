import Astra.Metric

/-! The target problem is defined on a Boolean matrix, independently of exact cover.
A true diagonal represents closed neighborhoods and always agrees with a partition. -/
namespace Astra

abbrev Matrix := List (List Bool)
abbrev Index (G : Matrix) := Fin G.length

def positive (G : Matrix) (i j : Index G) : Prop := G[i][j.val]? = some true

def Complete (G : Matrix) : Prop :=
  (∀ i : Index G, G[i].length = G.length) ∧ (∀ i, positive G i i) ∧
  ∀ i j, positive G i j ↔ positive G j i

noncomputable def loadAt (G : Matrix) (P : Setoid (Index G)) (i : Index G) : Nat :=
  count (List.finRange G.length) (Diff (positive G i) (P.r i))

noncomputable def cost (G : Matrix) (P : Setoid (Index G)) : Nat :=
  ((List.finRange G.length).map (loadAt G P)).foldr max 0

private theorem max_le {k : Nat} (xs : List Nat) :
    xs.foldr max 0 ≤ k ↔ ∀ x ∈ xs, x ≤ k := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [Nat.max_le, ih]

theorem cost_le {G : Matrix} {P : Setoid (Index G)} {k : Nat} :
    cost G P ≤ k ↔ ∀ i, loadAt G P i ≤ k := by
  simp [cost, max_le]

private theorem minimum {p : Nat → Prop} (n : Nat) (hn : p n) :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ j, j < n ∧ p j
    · obtain ⟨j,hj,hp⟩ := h
      exact ih j hj hp
    · exact ⟨n, hn, fun j hj => Nat.le_of_not_gt fun lt => h ⟨j,lt,hj⟩⟩

private theorem attained (G : Matrix) :
    ∃ k, (∃ P, cost G P = k) ∧ ∀ j, (∃ P, cost G P = j) → k ≤ j := by
  let single : Setoid (Index G) := ⟨Eq, ⟨fun _ => rfl, Eq.symm, Eq.trans⟩⟩
  exact minimum (cost G single) ⟨single,rfl⟩

noncomputable def opt (G : Matrix) : Nat := Classical.choose (attained G)

theorem opt_le {G : Matrix} {k : Nat} :
    opt G ≤ k ↔ ∃ P, cost G P ≤ k := by
  obtain ⟨⟨P,hP⟩,lo⟩ := Classical.choose_spec (attained G)
  exact ⟨fun h => ⟨P,hP ▸ h⟩, fun ⟨Q,h⟩ => Nat.le_trans (lo _ ⟨Q,rfl⟩) h⟩

end Astra
