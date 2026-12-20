import Canon

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m b n : ℕ} {X : Type}

def alphabet (m : ℕ) : List Bits :=
  [] :: (wordKey (Finset.univ : Word m)).map (fun p => [p])

def symbol : Option (Cube m) → Bits
  | none => []
  | some p => [List.ofFn p]

theorem alphabet_mem (m : ℕ) (u : Bits) :
    u ∈ alphabet m ↔ ∃ z : Option (Cube m), True ∧ symbol z = u := by
  simp only [alphabet,wordKey,bits,List.mem_cons,List.mem_map,ordered_mem,Finset.mem_univ,
    true_and]
  constructor
  · rintro (rfl|⟨_,⟨p,rfl⟩,rfl⟩)
    · exact ⟨none,rfl⟩
    · exact ⟨some p,rfl⟩
  · rintro ⟨_|p,rfl⟩
    · exact .inl rfl
    · exact .inr ⟨_,⟨p,rfl⟩,rfl⟩

@[simp] theorem alphabet_length (m : ℕ) : (alphabet m).length = 2^m + 1 := by
  simp [alphabet,wordKey,bits]

theorem read_row (f : Fin n → Option (Cube m)) :
    canon (List.ofFn (symbol ∘ f)).flatten = wordKey (readSlots f) := by
  apply canon_eq
  intro p
  simp only [List.mem_flatten,List.mem_ofFn,Function.comp_apply,
    readSlots,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,hp⟩
    cases h : f i with
    | none => simp [h,symbol] at hp
    | some a =>
      simp [h,symbol] at hp
      exact ⟨a,⟨i,h⟩,hp.symm⟩
  · rintro ⟨a,⟨i,h⟩,rfl⟩
    exact ⟨_,⟨i,rfl⟩,by simp [h,symbol]⟩

def slotRows (m n : ℕ) := (tuples (alphabet m) n).map (fun l => canon l.flatten)

theorem slotRows_mem (m n : ℕ) (w : Bits) :
    w ∈ slotRows m n ↔ ∃ Y ∈ slots (Cube m) n, wordKey Y = w := by
  simp only [slotRows,List.mem_map,tuples_image (alphabet_mem m)]
  constructor
  · rintro ⟨_,⟨f,_,rfl⟩,rfl⟩
    exact ⟨_,Finset.mem_image_of_mem readSlots (Finset.mem_univ f),(read_row f).symm⟩
  · rintro ⟨Y,hY,rfl⟩
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hY
    exact ⟨_,⟨f,fun _ => trivial,rfl⟩,read_row f⟩

theorem slot_canon (m n : ℕ) :
    canon (slotRows m n) = (wordList (slots (Cube m) n)).map wordKey :=
  canon_eq (slotRows_mem m n)

variable {ι : X ↪ List Bool} {M N R : X → ℕ}

theorem alphabet_poly (dim : ComputableInPolyTime M ι encUnary)
    (size : ComputableInPolyTime N ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => alphabet (M x)) ι (encList encBits) := by
  have h := canon_poly point_compare (cube_poly dim size pos bound)
  simp_rw [cube_canon] at h
  exact cons' (const []) (mapWithInput h (cons' (snd ι encPoint) (const [])))

theorem slotRows_poly (dim : ComputableInPolyTime M ι encUnary)
    (size : ComputableInPolyTime N ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) (count : ComputableInPolyTime R ι encUnary)
    (capacity : PolyBounded (fun x => (ι x).length) (fun x => (2^M x+1)^R x)) :
    ComputableInPolyTime (fun x => slotRows (M x) (R x)) ι (encList encBits) := by
  have h := alphabet_poly dim size pos bound
  refine mapWithInput (tuples_poly h count ?_) ?_
  · simpa only [alphabet_length, Nat.max_eq_right (Nat.le_add_left 1 _)] using capacity
  · exact canon_poly point_compare ((flatten encPoint).comp (snd ι (encList encBits)))

end General.Compressed
