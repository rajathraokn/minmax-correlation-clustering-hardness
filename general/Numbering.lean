import Growing

namespace General.Compressed

variable {α : Type} [DecidableEq α] {m b : ℕ}

/-- Only positions that occur get short names. The fallback is never
queried during generation. It makes the name map injective globally. -/
def short (L : List α) (fallback : α ↪ ℕ) : α ↪ ℕ where
  toFun x := if x ∈ L then L.idxOf x else L.length + fallback x
  inj' := by
    intro x y he
    dsimp only at he
    split_ifs at he with hx hy hy
    · exact (List.idxOf_inj hx).mp he
    · have h := List.idxOf_lt_length_of_mem hx
      omega
    · have h := List.idxOf_lt_length_of_mem hy
      omega
    exact fallback.injective (Nat.add_left_cancel he)

theorem short_mem {L : List α} {x : α} (hx : x ∈ L) (fallback : α ↪ ℕ) :
    short L fallback x = L.idxOf x ∧ short L fallback x < L.length := by
  have he : short L fallback x = L.idxOf x := by
    change (if x ∈ L then L.idxOf x else L.length + fallback x) = _
    rw [ite_eq_left hx]
  exact ⟨he,he.trans_lt (List.idxOf_lt_length_of_mem hx)⟩

noncomputable def words (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  ∅ :: (queries G b).toList ++ T.toList.flatMap fun t => t.1 :: List.ofFn t.2

noncomputable def dictionary (G : Instance m) (T : Finset (Probe (Cube m) b)) :=
  (words G T).flatMap fun w => [(false,w),(true,w)]

noncomputable def index (G : Instance m) (T : Finset (Probe (Cube m) b)) : Names m :=
  short (dictionary G T) ((Finite.equivFin _).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩)

theorem in_words (G : Instance m) (T : Finset (Probe (Cube m) b)) (p : Bool) (x : Word m)
    (hx : x = ∅ ∨ x ∈ queries G b ∨ ∃ t ∈ T, x = t.1 ∨ ∃ i, t.2 i = x) :
    index G T (p,x) = (dictionary G T).idxOf (p,x) ∧
    index G T (p,x) < (dictionary G T).length := by
  apply short_mem
  apply List.mem_flatMap.mpr
  refine ⟨x,?_,by cases p <;> simp⟩
  simpa only [words,List.mem_append,List.mem_cons,Finset.mem_toList,List.mem_flatMap,List.mem_ofFn,Set.mem_range,or_assoc] using hx

private theorem fixed_blocks {X Y : Type} (l : List X) (f : X → List Y) (k : ℕ)
    (h : ∀ a, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

theorem dictionary_length (G : Instance m) (T : Finset (Probe (Cube m) b)) :
    (dictionary G T).length = ((queries G b).card + 1 + T.card*(b+2))*2 := by
  unfold dictionary words
  rw [fixed_blocks _ _ 2 (fun _ => rfl)]
  simp only [List.length_append,List.length_cons,Finset.length_toList,
    fixed_blocks T.toList (fun t => t.1 :: List.ofFn t.2) (b+2)
      (fun _ => by rw [List.length_cons,List.length_ofFn])]

end General.Compressed
