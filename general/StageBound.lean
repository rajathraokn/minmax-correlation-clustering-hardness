import Layers

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

abbrev Families := List Bits × List (List Bits)
abbrev encFamilies := encProd (encList encBits) (encList (encList encBits))

def stage (b m : ℕ) : Families :=
  (keysOf (targets b m),(testList (probes b m)).map testKey)

def wordSpace (N : ℕ) := N * (2 * (N * (2 * 1 + 1)) + 1)
def stageSpace (N : ℕ) :=
  let word := wordSpace N
  let row := (N+2)*(2*word+1)
  2 * (N^(4*8) * (2*word+1)) + 1 + N^(4*8) * (2*row+1)

variable {m b N i : ℕ}

private theorem word_space (hN : 2 ≤ N) (hm : m ≤ scale N) (Y : Word m) :
    (encBits (wordKey Y)).length ≤ wordSpace N := by
  have sm : m ≤ Nat.log 2 N := hm.trans ((Nat.sqrt_le_self _).trans (Nat.div_le_self _ _))
  have small : (wordKey Y).length ≤ N := by
    rw [wordKey,List.length_map,bits,ordered_length]
    exact (Finset.card_le_univ _).trans ((cube_card m).le.trans
      (Nat.pow_le_of_le_log (by omega) sm))
  refine (length_encList_le encPoint (wordKey Y) (b := N * (2*1+1)) ?_).trans
    (Nat.mul_le_mul_right _ small)
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  refine (length_encList_le encBool (List.ofFn p) (b := 1) (by intro a _; cases a <;> decide)).trans
    (Nat.mul_le_mul_right _ ?_)
  rw [List.length_ofFn]
  exact sm.trans (Nat.log_le_self _ _)

theorem stage_space (hN : 2 ≤ N) (hm : m ≤ scale N) :
    (encFamilies (stage (scale N) m)).length ≤ stageSpace N := by
  let b := scale N
  have le : b ≤ N :=
    (Nat.sqrt_le_self _).trans ((Nat.div_le_self _ _).trans (Nat.log_le_self _ _))
  obtain ⟨_,_,_,hp,ht⟩ := cascade b m
  have cap := (budget_le (scale_pos hN) hm).trans (scale_poly hN 8)
  have ys : (keysOf (targets b m)).length ≤ N^(4*8) := by
    rw [keysOf,List.length_map,wordList,ordered_length]
    exact ht.trans cap
  have ts : ((testList (probes b m)).map testKey).length ≤ N^(4*8) := by
    rw [List.length_map,testList,ordered_length]
    exact hp.trans cap
  have row (t : Probe (Cube m) b) :
      (encList encBits (testKey t)).length ≤ (N+2)*(2*wordSpace N+1) := by
    refine (length_encList_le encBits (testKey t) (b := wordSpace N) ?_).trans
      (Nat.mul_le_mul_right _ ?_)
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact word_space hN hm _
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hu
      exact word_space hN hm _
    · rw [testKey,List.length_cons,List.length_ofFn]
      omega
  rw [encFamilies,length_encProd]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _
    ((length_encList_le encBits _ (b := wordSpace N) ?_).trans (Nat.mul_le_mul_right _ ys))) _)
    ((length_encList_le (encList encBits) _ (b := (N+2)*(2*wordSpace N+1)) ?_).trans
      (Nat.mul_le_mul_right _ ts))
  · intro u hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact word_space hN hm _
  · intro u hu
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hu
    exact row p

variable {X : Type} {ι : X ↪ List Bool} {size dim : X → ℕ}

theorem stage_bound (hn : ComputableInPolyTime size ι encUnary) :
    PolyBounded (fun x => (ι x).length) (fun x => stageSpace (size x)) := by
  have h : PolyBounded (fun x => (ι x).length) size := by simpa using hn.polyBounded_length
  have w := h.mul (((PolyBounded.const 2).mul (h.mul (PolyBounded.const (2*1+1)))).add
    (PolyBounded.const 1))
  have t := ((PolyBounded.const 2).mul w).add (PolyBounded.const 1)
  have r := (h.add (PolyBounded.const 2)).mul t
  exact (((PolyBounded.const 2).mul ((h.pow (4*8)).mul t)).add (PolyBounded.const 1)).add
    ((h.pow (4*8)).mul (((PolyBounded.const 2).mul r).add (PolyBounded.const 1)))

end General.Compressed
