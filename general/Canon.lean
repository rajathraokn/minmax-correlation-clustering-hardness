import Assemble
import PowerRun
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Lex
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List.Sort
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListToBits

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {α β X : Type}

def CompareTime [LinearOrder α] (e : α ↪ List Bool) :=
  ComputableInPolyTime (fun x : α × α => decide (x.1 ≤ x.2)) (encProd e e) encBool

theorem point_compare : CompareTime encPoint :=
  bits_lex_le.comp ((listToBits.comp (fst _ _)).prod (listToBits.comp (snd _ _)))

section
variable [LinearOrder α] {e : α ↪ List Bool}

private def compareRows (x y : List α) :=
  (((x.zip y).filter (fun p => decide (p.1 ≠ p.2))).map fun p => decide (p.1 ≤ p.2)).headD
    (decide (x.length ≤ y.length))

private theorem compareRows_eq (x y : List α) : compareRows x y = decide (x ≤ y) := by
  induction x generalizing y with
  | nil => simp [compareRows,List.isPrefix_le List.nil_prefix]
  | cons a x ih =>
    cases y with
    | nil => simp [compareRows,not_le.mpr (show [] < a :: x from List.Lex.nil)]
    | cons b y =>
      by_cases h : a = b
      · subst b
        simpa [compareRows,List.cons_le_cons_iff'] using ih y
      · simp [compareRows,List.cons_le_cons_iff',h,lt_iff_le_and_ne]

theorem CompareTime.rows (h : CompareTime e) : CompareTime (encList e) := by
  unfold CompareTime at *
  let E := encProd (encList e) (encList e)
  have z := snd E (encProd e e)
  have diff := filterWithInput (test := fun _ p => decide (p.1 ≠ p.2))
    (zip e e) (decide_ne z.fst' z.snd')
  have steps := mapWithInput (f := fun _ p => decide (p.1 ≤ p.2)) diff (h.comp z)
  have endp := unary_le' (length_list' (fst (encList e) (encList e)))
    (length_list' (snd (encList e) (encList e)))
  exact (listHeadDWithInput steps endp).of_enc_eq (fun p => congrArg encBool
    (compareRows_eq p.1 p.2).symm)

def canon (xs : List α) := xs.dedup.mergeSort (fun a b => decide (a ≤ b))

theorem canon_poly {ι : X ↪ List Bool} {xs : X → List α} (cmp : CompareTime e)
    (hx : ComputableInPolyTime xs ι (encList e)) :
    ComputableInPolyTime (fun x => canon (xs x)) ι (encList e) := by
  unfold CompareTime at cmp
  let V := encProd ι e
  exact mergeSortWithInput (r := fun _ a b => a ≤ b) (dedup hx)
    (cmp.comp ((fst V e).snd'.prod (snd V e))) (fun _ _ _ _ => le_trans)
    (fun _ _ _ => le_total _ _)

@[simp] theorem mem_canon {a : α} {xs : List α} : a ∈ canon xs ↔ a ∈ xs := by
  simp [canon]

theorem canon_eq {f : β → α} {hf : Function.Injective f}
    {xs : List α} {S : Finset β}
    (mem : ∀ a, a ∈ xs ↔ ∃ b ∈ S, f b = a) :
    canon xs = (ordered f hf S).map f := by
  have sort : (canon xs).Pairwise (· ≤ ·) := by
    simpa [canon] using List.pairwise_mergeSort (le := fun a b : α => decide (a ≤ b))
      (by simp; exact fun _ _ _ => le_trans) (by simp; exact le_total) xs.dedup
  have nd : (canon xs).Nodup := (List.mergeSort_perm xs.dedup _).nodup_iff.mpr xs.nodup_dedup
  let _ := LinearOrder.lift' f hf
  have tgt : (ordered f hf S).Pairwise (· ≤ ·) := Finset.pairwise_sort S (· ≤ ·)
  apply List.Perm.eq_of_pairwise' sort (tgt.map f (fun _ _ h => h))
  apply (List.perm_ext_iff_of_nodup nd (ordered_nd.map hf)).mpr
  intro a
  simpa only [mem_canon,List.mem_map,ordered_mem] using mem a

end

theorem tuples_image {A : List α} {f : β → α} {P : β → Prop}
    (mem : ∀ a, a ∈ A ↔ ∃ b, P b ∧ f b = a) (n : ℕ) (w : List α) :
    w ∈ tuples A n ↔ ∃ g : Fin n → β, (∀ i, P (g i)) ∧ List.ofFn (f ∘ g) = w := by
  rw [tuples_mem]
  constructor
  · rintro ⟨rfl,h⟩
    choose g hg eq using fun i : Fin w.length => (mem _).mp (h _ (w.get_mem i))
    exact ⟨g,hg,by rw [show f ∘ g = w.get from funext eq,List.ofFn_get]⟩
  · rintro ⟨g,hg,rfl⟩
    refine ⟨List.length_ofFn,?_⟩
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact (mem _).mpr ⟨g i,hg i,rfl⟩

theorem cube_canon (m : ℕ) :
    canon (tuples [false,true] m) = wordKey (Finset.univ : Word m) := by
  apply canon_eq
  intro a
  rw [tuples_mem]
  constructor
  · rintro ⟨rfl,_⟩
    exact ⟨a.get,Finset.mem_univ _,List.ofFn_get a⟩
  · rintro ⟨x,_,rfl⟩
    exact ⟨List.length_ofFn,fun b _ => by cases b <;> simp⟩

end General.Compressed
