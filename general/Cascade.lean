import LocalTests
import Bounds

namespace General.Compressed

variable {b m : ℕ}

def liftTest (t : Cube m) (z : Probe (Cube m) b) : Probe (Cube (m+1)) b :=
  (pull (fold t) z.1,fun i => pull (fold t) (z.2 i))

def nextTests (T : Finset (Probe (Cube m) b)) :=
  shifts m b ∪ Finset.univ.biUnion fun t : Cube m => T.image (liftTest t)

def nextSets (Y : Finset (Finset (Cube m))) :=
  Finset.univ.biUnion fun t : Cube m => Y.image (pull (fold t))

theorem next_legal {T : Finset (Probe (Cube m) b)} (ok : ∀ z ∈ T, Legal z) :
    ∀ z ∈ nextTests T, Legal z := by
  intro z hz
  rcases Finset.mem_union.mp hz with h|h
  · obtain ⟨_,_,ht⟩ := Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp ht).2
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp h
  obtain ⟨z,hmem,rfl⟩ := Finset.mem_image.mp ht
  intro i j hij x
  simp only [liftTest,mem_pull]
  exact ok z hmem i j hij (fold t x)

def Rules {α : Type} (T : Finset (Probe α b)) :=
  ∀ A : Finset α → Prop, ¬ A ∅ → (∀ z ∈ T, Pass A z) → NoPack b A

theorem next_rules (big : cutoff b < 2^m) {T : Finset (Probe (Cube m) b)} (ok : Rules T) :
    Rules (nextTests T) := by
  intro A zero hw
  apply descend big zero (shifts_ok fun z h => hw z (Finset.mem_union_left _ h))
  intro t
  apply ok
  · simpa only [Function.comp_apply,pull_empty] using zero
  intro z hz
  exact hw (liftTest t z) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨t,Finset.mem_univ _,Finset.mem_image_of_mem _ hz⟩))

theorem next_separates (big : cutoff b < 2^m) {Y : Finset (Finset (Cube m))}
    (ok : Separates b Y) : Separates b (nextSets Y) := by
  intro P R hp hr dis
  have count : (forbid P R).card < 2^m := by
    refine lt_of_le_of_lt ((forbid_card _ _).trans ((Nat.mul_le_mul hp hr).trans ?_)) big
    unfold cutoff
    calc
      _ ≤ ((b+1)*(b+1))*((b+1)*(b+1)) := by gcongr <;> omega
      _ = (b+1)^4 := by ring
      _ ≤ _ := by omega
  obtain ⟨t,ht⟩ := avoid count
  obtain ⟨y,hy,sub,sep⟩ := ok _ _ (Finset.card_image_le.trans hp)
    (Finset.card_image_le.trans hr) (disjoint_fold P R t dis ht)
  refine ⟨pull (fold t) y, Finset.mem_biUnion.mpr
    ⟨t,Finset.mem_univ _,Finset.mem_image_of_mem _ hy⟩,?_,?_⟩
  · exact fun _ hx => mem_pull.mpr (sub (Finset.mem_image_of_mem _ hx))
  exact Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp sep (Finset.mem_image_of_mem _ hx) (mem_pull.mp hy)

theorem next_tests_card (T : Finset (Probe (Cube m) b)) :
    (nextTests T).card ≤ (2^(m+1)+1)^b * (2^m)^(b+1) + 2^m * T.card := by
  refine (Finset.card_union_le ..).trans (Nat.add_le_add (shifts_card _ _) ?_)
  rw [← cube_card m,← Finset.card_univ]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)

theorem next_sets_card (Y : Finset (Finset (Cube m))) :
    (nextSets Y).card ≤ 2^m * Y.card := by
  rw [← cube_card m,← Finset.card_univ]
  exact Finset.card_biUnion_le_card_mul _ _ _ (fun _ _ => Finset.card_image_le)

def targets (b : ℕ) : (m : ℕ) → Finset (Finset (Cube m))
  | 0 => slots (Cube 0) (b*b)
  | m+1 => if cutoff b < 2^m then nextSets (targets b m) else slots (Cube (m+1)) (b*b)

def probes (b : ℕ) : (m : ℕ) → Finset (Probe (Cube m) b)
  | 0 => direct (Cube 0) b
  | m+1 => if cutoff b < 2^m then nextTests (probes b m) else direct (Cube (m+1)) b

def Correct (b m : ℕ) (T : Finset (Probe (Cube m) b)) (Y : Finset (Finset (Cube m))) :=
  (∀ t ∈ T, Legal t) ∧ Rules T ∧ Separates b Y ∧ T.card ≤ budget b m ∧ Y.card ≤ budget b m

private theorem stop (h : 2^m ≤ 2*cutoff b) :
    Correct b m (direct (Cube m) b) (slots (Cube m) (b*b)) := by
  have le : Fintype.card (Cube m) + 1 ≤ 2*cutoff b + 1 := by rw [cube_card]; omega
  have cap : base b ≤ budget b m := by cases m <;> rw [budget]; omega
  refine ⟨fun _ ht => (Finset.mem_filter.mp ht).2,fun A => direct_ok A,?_,?_,?_⟩
  · intro P R hp _ dis
    exact ⟨P,mem_slots hp,Finset.Subset.rfl,dis.symm⟩
  · exact (direct_card _ _).trans ((Nat.pow_le_pow_left (Nat.pow_le_pow_left le _) _).trans
      ((Nat.le_add_right _ _).trans cap))
  exact (slots_card _ _).trans ((Nat.pow_le_pow_left le _).trans
    ((Nat.le_add_left _ _).trans cap))

/-- The same sequence of two-to-one maps supplies all packing tests
and all projected-list separators. -/
theorem cascade (b m : ℕ) : Correct b m (probes b m) (targets b m) := by
  induction m with
  | zero =>
    rw [probes,targets]
    apply stop
    have pos : 0 < (b+1)^4 := Nat.pow_pos (by omega)
    unfold cutoff
    omega
  | succ m ih =>
    rw [probes,targets]
    split
    · rename_i big
      obtain ⟨leg,ru,sep,tc,yc⟩ := ih
      refine ⟨next_legal leg,next_rules big ru,next_separates big sep,?_,?_⟩
      · rw [budget]
        exact (next_tests_card _).trans (Nat.add_le_add (Nat.le_add_left _ _)
          (Nat.mul_le_mul_left _ tc))
      rw [budget]
      exact (next_sets_card _).trans ((Nat.mul_le_mul_left _ yc).trans (Nat.le_add_left _ _))
    · rename_i small
      apply stop
      rw [pow_succ]
      omega

end General.Compressed
