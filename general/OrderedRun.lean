import Realization
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Lex

/-! Executable orderings of the entries we actually use. No ordering
or listing of the ambient powerset is required. -/
namespace General.Compressed

variable {α β : Type} {m b : ℕ}

def ordered [LinearOrder β] (f : α → β) (hf : Function.Injective f) (s : Finset α) :=
  let _ := LinearOrder.lift' f hf
  s.sort

@[simp] theorem ordered_mem [LinearOrder β] {f : α → β} {hf : Function.Injective f}
    {s : Finset α} {x : α} : x ∈ ordered f hf s ↔ x ∈ s := by
  let _ := LinearOrder.lift' f hf
  exact Finset.mem_sort _

@[simp] theorem ordered_length [LinearOrder β] {f : α → β} {hf : Function.Injective f}
    {s : Finset α} : (ordered f hf s).length = s.card := by
  let _ := LinearOrder.lift' f hf
  exact Finset.length_sort _

theorem ordered_nd [LinearOrder β] {f : α → β} {hf : Function.Injective f}
    {s : Finset α} : (ordered f hf s).Nodup := by
  let _ := LinearOrder.lift' f hf
  exact Finset.sort_nodup _ _

def bits (X : Word m) := ordered List.ofFn List.ofFn_injective X

@[simp] theorem bits_set (X : Word m) : (bits X).toFinset = X := by
  ext
  simp [bits]

def wordKey (X : Word m) := (bits X).map List.ofFn

theorem word_inj : Function.Injective (wordKey (m := m)) := by
  intro X Y eq
  have h : bits X = bits Y := List.map_injective_iff.mpr List.ofFn_injective eq
  simpa only [bits_set] using congrArg List.toFinset h

def wordList (Q : Finset (Word m)) := ordered wordKey word_inj Q

def testKey (z : Probe (Cube m) b) :=
  wordKey z.1 :: List.ofFn (fun i => wordKey (z.2 i))

theorem test_inj : Function.Injective (testKey (m := m) (b := b)) := by
  intro t u h
  obtain ⟨eq,h'⟩ := List.cons.inj h
  exact Prod.ext (word_inj eq)
    (funext fun i => word_inj (congrFun (List.ofFn_injective h') i))

def testList (T : Finset (Probe (Cube m) b)) := ordered testKey test_inj T

@[simp] theorem mem_wordList {Q : Finset (Word m)} {x : Word m} :
    x ∈ wordList Q ↔ x ∈ Q := ordered_mem

@[simp] theorem mem_testList {T : Finset (Probe (Cube m) b)} {z : Probe (Cube m) b} :
    z ∈ testList T ↔ z ∈ T := ordered_mem

end General.Compressed
