import Descent

namespace General.Compressed

variable {α : Type} [Fintype α] [DecidableEq α] {m b : ℕ}

def readSlots {n : ℕ} (f : Fin n → Option α) : Finset α :=
  Finset.univ.filter fun a => ∃ i, f i = some a

def slots (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :=
  Finset.univ.image (readSlots (α := α) (n := n))

theorem mem_slots {S : Finset α} {n : ℕ} (h : S.card ≤ n) : S ∈ slots α n := by
  classical
  obtain ⟨e⟩ : Nonempty (↥S ↪ Fin n) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let f (i : Fin n) : Option α := if hi : ∃ a : ↥S, e a = i then some hi.choose.val else none
  refine Finset.mem_image.mpr ⟨f,Finset.mem_univ _,?_⟩
  ext a
  simp only [readSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩
    unfold f at hi
    split at hi
    · rename_i h
      exact Option.some.inj hi ▸ h.choose.property
    · contradiction
  · intro ha
    refine ⟨e ⟨a,ha⟩,?_⟩
    have hex : ∃ z : ↥S, e z = e ⟨a,ha⟩ := ⟨_,rfl⟩
    simp only [f,dite_eq_left hex,e.injective hex.choose_spec]

theorem slots_card (α : Type) [Fintype α] [DecidableEq α] (n : ℕ) :
    (slots α n).card ≤ (Fintype.card α+1)^n := by
  apply Finset.card_image_le.trans
  simp

instance legalDec (t : Probe α b) : Decidable (Legal t) := by
  unfold Legal
  infer_instance

/-- Enumerate legal empty-center tests using b slots for each leaf. -/
def direct (α : Type) [Fintype α] [DecidableEq α] (b : ℕ) :
    Finset (Probe α b) := by
  classical
  exact ((Fintype.piFinset fun _ : Fin (b+1) => slots α b).image
    (fun s => (∅,s))).filter Legal

theorem direct_card (α : Type) [Fintype α] [DecidableEq α] (b : ℕ) :
    (direct α b).card ≤ ((Fintype.card α+1)^b)^(b+1) := by
  unfold direct
  refine (Finset.card_filter_le ..).trans (Finset.card_image_le.trans ?_)
  rw [Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (slots_card α b) _

theorem direct_ok (A : Finset α → Prop) (zero : ¬ A ∅)
    (weak : ∀ t ∈ direct α b, Pass A t) : NoPack b A := by
  classical
  intro s small act dis
  have legal : Legal (∅,s) := by
    intro i j hij x
    simp only [Finset.notMem_empty,iff_false,not_not]
    exact fun hx => Finset.disjoint_left.mp (dis i j hij) hx
  have mem : (∅,s) ∈ direct α b :=
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨s,
      Fintype.mem_piFinset.mpr (fun i => mem_slots (small i)),rfl⟩,legal⟩
  obtain ⟨i,hi⟩ := weak _ mem
  exact zero (hi.mp (act i))

def shifts (m b : ℕ) : Finset (Probe (Cube (m+1)) b) := by
  classical
  exact (slots (Cube (m+1)) b).biUnion fun S =>
    (Finset.univ.image (shiftTest (b := b) S)).filter Legal

theorem shifts_card (m b : ℕ) :
    (shifts m b).card ≤ (2^(m+1)+1)^b * (2^m)^(b+1) := by
  unfold shifts
  refine (Finset.card_biUnion_le_card_mul _ _ ((2^m)^(b+1)) ?_).trans
    (Nat.mul_le_mul_right _ (by simpa only [cube_card] using slots_card (Cube (m+1)) b))
  intro S _
  refine (Finset.card_filter_le ..).trans (Finset.card_image_le.trans ?_)
  simp [Cube]

theorem shifts_ok {A : Finset (Cube (m+1)) → Prop}
    (weak : ∀ t ∈ shifts m b, Pass A t) : ShiftOK b A := by
  classical
  intro S small f dis
  exact weak _ (Finset.mem_biUnion.mpr ⟨S,mem_slots small,Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩,shift_legal dis⟩⟩)

end General.Compressed
