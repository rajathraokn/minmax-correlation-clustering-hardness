import Coordinate

/-! Represent a p-symbol alphabet inside the existing padded cube. When
the cube is already smaller, the identity code is sufficient. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m p k : ℕ}

def embedCode (p : ℕ) (f : Cube m → ℕ → ℕ) (x : Cube m) (t : ℕ) : Cube m :=
  let L := bits (Finset.univ : Word m)
  if p ≤ L.length then L.getD (f x t) x else x

theorem embed_separated {η : ℝ} (f : Cube m → ℕ → ℕ) (bound : ∀ x t, f x t < p)
    (sep : Separated k f η) : Separated k (embedCode p f) η := by
  intro a b hab
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (sep a b hab)
  intro t ht
  obtain ⟨mem,he⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨mem,?_⟩
  let L := bits (Finset.univ : Word m)
  by_cases h : p ≤ L.length
  · have nd : L.Nodup := ordered_nd
    have ha := (bound a t).trans_le h
    have hb := (bound b t).trans_le h
    simp only [embedCode,← show L = bits (Finset.univ : Word m) from rfl,h,↓reduceIte,
      List.getD_eq_getElem?_getD,List.getElem?_eq_getElem ha,List.getElem?_eq_getElem hb,
      Option.getD_some] at he
    exact nd.getElem_inj_iff.mp he
  · exact (hab (by simpa [embedCode, show ¬ p ≤ (bits (Finset.univ : Word m)).length from h]
        using he)).elim

theorem embed_alphabet (f : Cube m → ℕ → ℕ) (bound : ∀ x t, f x t < p) :
    ∃ S : Finset (Cube m), S.card ≤ p ∧ ∀ x t, embedCode p f x t ∈ S := by
  let L := bits (Finset.univ : Word m)
  refine ⟨(L.take p).toFinset,(L.take p).toFinset_card_le.trans (List.length_take_le _ _),?_⟩
  intro x t
  rw [List.mem_toFinset]
  by_cases h : p ≤ L.length
  · have hi : f x t < (L.take p).length := by rw [List.length_take,min_eq_left h]; exact bound _ _
    have mem := List.getElem_mem hi
    rw [List.getElem_take] at mem
    have hx := (bound x t).trans_le h
    change (if p ≤ L.length then L.getD (f x t) x else x) ∈ _
    simpa [h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx] using mem
  · rw [List.take_of_length_le (by omega : L.length ≤ p)]
    exact ordered_mem.mpr (Finset.mem_univ _)

def embedWord (p : ℕ) (L : Bits) (x : Point) (n : ℕ) :=
  if p ≤ L.length then L.getD n x else x

theorem embed_eq (f : Cube m → ℕ → ℕ) (x : Cube m) (t : ℕ) :
    embedWord p (wordKey (Finset.univ : Word m)) (List.ofFn x) (f x t) =
      List.ofFn (embedCode p f x t) := by
  simp only [embedWord,wordKey,embedCode,List.length_map]
  split
  · simp [List.getD_eq_getElem?_getD,List.getElem?_map,Option.getD_map]
  · rfl

variable {X : Type} {ι : X ↪ List Bool} {P n : X → ℕ} {L : X → Bits} {x : X → Point}

theorem embedWord_poly (size : ComputableInPolyTime P ι encUnary)
    (labels : ComputableInPolyTime L ι encBits)
    (word : ComputableInPolyTime x ι encPoint) (index : ComputableInPolyTime n ι encUnary) :
    ComputableInPolyTime (fun z => embedWord (P z) (L z) (x z) (n z)) ι encPoint := by
  have t := ComputableInPolyTime.ite (unary_le' size (length_list' labels))
    (listGetD_dyn labels index word) word
  simpa [embedWord] using t

end General.Compressed
