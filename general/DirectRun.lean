import LegalRun
import TreeMachine
import QueryRun

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m b : ℕ}

def toKey (p : Pattern) := p.1 :: p.2

def legalKeys (ps : List Pattern) := (ps.filter testAdditions).map toKey

theorem legalKeys_poly : ComputableInPolyTime legalKeys (encList encPattern)
    (encList (encList encBits)) := by
  have t := snd (encList encPattern) encPattern
  exact mapWithInput (filterWithInput (test := fun _ => testAdditions) id'
    (testAdditions_poly.comp t)) (cons' t.fst' t.snd')

def directKeys (m b : ℕ) :=
  legalKeys ((tuples (slotRows m b) (b+1)).map fun ys => ([],ys))

theorem directKeys_mem (m b : ℕ) (k : List Bits) :
    k ∈ directKeys m b ↔ ∃ z ∈ direct (Cube m) b, testKey z = k := by
  have ok (s : Fin (b+1) → Word m) :
      testAdditions ([], List.ofFn (wordKey ∘ s)) = true ↔ Legal (b := b) (∅,s) := by
    have empty : wordKey (∅ : Word m) = [] := by simp [wordKey,bits,ordered]
    simpa only [patternOf,empty,Function.comp_def] using
      testAdditions_iff (b := b) (m := m) (∅,s) (fun _ => Finset.empty_subset _)
  have key (s : Fin (b+1) → Word m) :
      toKey ([], List.ofFn (wordKey ∘ s)) = testKey (b := b) (∅,s) := by
    simp [toKey,testKey,Function.comp_def,wordKey,bits,ordered]
  have mem (a : Bits) : a ∈ slotRows m b ↔
      ∃ Y, Y ∈ slots (Cube m) b ∧ wordKey Y = a := slotRows_mem m b a
  simp only [directKeys,legalKeys,List.mem_map,List.mem_filter,tuples_image mem,direct,
    Finset.mem_filter,Finset.mem_image,Fintype.mem_piFinset]
  constructor
  · rintro ⟨_,⟨⟨_,⟨s,hs,rfl⟩,rfl⟩,h⟩,rfl⟩
    exact ⟨_,⟨⟨s,hs,rfl⟩,(ok s).mp h⟩,(key s).symm⟩
  · rintro ⟨_,⟨⟨s,hs,rfl⟩,h⟩,rfl⟩
    exact ⟨_,⟨⟨_,⟨s,hs,rfl⟩,rfl⟩,(ok s).mpr h⟩,key s⟩

theorem base_bound {N m : ℕ} (pos : 2 ≤ N) (small : 2^m ≤ 2*cutoff (scale N)) :
    ((2^m+1)^scale N)^(scale N+1) + (2^m+1)^(scale N*scale N) ≤ N^(4*8) := by
  apply le_trans _ ((budget_le (m := 0) (scale_pos pos) (Nat.zero_le _)).trans (scale_poly pos 8))
  rw [budget,base]
  gcongr

variable {X : Type} {ι : X ↪ List Bool} {N M : X → ℕ}

theorem base_poly (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x))
    (small : ∀ x, 2^M x ≤ 2*cutoff (scale (N x))) :
    ComputableInPolyTime (fun x => (keysOf (slots (Cube (M x)) (scale (N x)*scale (N x))),
      directKeys (M x) (scale (N x)))) ι
      (encProd (encList encBits) (encList (encList encBits))) := by
  have hn : PolyBounded (fun x => (ι x).length) N := by simpa using size.polyBounded_length
  have cap := hn.pow (4*8)
  have width := unary_scale.comp size
  have l := slotRows_poly dim size pos bound width (cap.mono (by
    intro x
    exact (Nat.le_self_pow (Nat.succ_ne_zero (scale (N x))) _).trans
      ((Nat.le_add_right _ _).trans (base_bound (pos x) (small x)))))
  have r := slotRows_poly dim size pos bound (unary_mul' width width) (cap.mono (by
    intro x
    exact (Nat.le_add_left _ _).trans (base_bound (pos x) (small x))))
  have targetsTime := canon_poly point_compare.rows r
  simp_rw [slot_canon] at targetsTime
  refine targetsTime.prod (legalKeys_poly.comp (mapWithInput
    (tuples_poly l (unary_add' width (const 1)) ?_) (f := fun _ w => ([],w))
    ((const []).prod (snd ι (encList encBits)))))
  apply cap.mono
  intro x
  simp only [slotRows,List.length_map,tuples_length,alphabet_length]
  rw [Nat.max_eq_right (Nat.one_le_pow _ _ (Nat.succ_pos _))]
  exact (Nat.le_add_right _ _).trans (base_bound (pos x) (small x))

end General.Compressed
