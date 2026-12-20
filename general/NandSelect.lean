import NandOutput
import NandMachine

/-! A constant and a single conditional overwrite each cost three gates.
All addresses refer to the current trace, including the accumulator. -/
namespace General.Compressed.NandCode

def seed (n : ℕ) (b : Bool) : List Pos :=
  [(0,0),(0,n),if b then (0,n) else (n+1,n+1)]

def select (n i : ℕ) (b : Bool) : List Pos :=
  [(i,i),(n-1,if b then n-1 else n),if b then (n,n+1) else (n+1,n+1)]

theorem seed_wf {n : ℕ} (h : 0 < n) (b : Bool) : gatesWF n (seed n b) := by
  cases b <;> simp [seed,gatesWF] <;> omega

theorem select_wf {n i : ℕ} (h : i < n) (b : Bool) : gatesWF n (select n i b) := by
  cases b <;> simp [select,gatesWF] <;> omega

theorem seed_wire (xs : Point) (h : 0 < xs.length) (b : Bool) :
    wire ((seed xs.length b).foldl step xs) (xs.length+2) = b := by
  have g := gate_eq xs _ (seed_wf h b)
  have e0 := g 0 (by simp [seed])
  have e1 := g 1 (by simp [seed])
  have e2 := g 2 (by simp [seed])
  have keep : wire ((seed xs.length b).foldl step xs) 0 = wire xs 0 := getD_foldl_step _ _ _ h
  simp only [seed,List.getElem_cons_succ,List.getElem_cons_zero,Nat.add_zero] at e0 e1 e2
  unfold seed at keep ⊢
  cases b <;> simp only [Bool.false_eq_true,ite_true,ite_false] at e0 e1 e2 keep ⊢
  · rw [e2,e1,e0,keep]; cases wire xs 0 <;> rfl
  · rw [e2,e0,keep]; cases wire xs 0 <;> rfl

theorem select_wire (xs : Point) {i : ℕ} (h : i < xs.length) (b : Bool) :
    wire ((select xs.length i b).foldl step xs) (xs.length+2) =
      if wire xs i then b else wire xs (xs.length-1) := by
  have g := gate_eq xs _ (select_wf h b)
  have e0 := g 0 (by simp [select])
  have e1 := g 1 (by simp [select])
  have e2 := g 2 (by simp [select])
  have keep (j) (hj : j < xs.length) :
      wire ((select xs.length i b).foldl step xs) j = wire xs j :=
    getD_foldl_step xs _ _ hj
  cases b <;> simp only [select,List.getElem_cons_succ,List.getElem_cons_zero,
    Nat.add_zero,Bool.false_eq_true,ite_true,ite_false] at e0 e1 e2 keep ⊢ <;>
    rw [e2,e1,e0,keep _ h,keep (xs.length-1) (by omega)] <;>
    cases wire xs i <;> simp

open Turing.MultiTapeTM ComputableInPolyTime
variable {X : Type} {ι : X ↪ List Bool} {n i : X → ℕ} {b : X → Bool}

theorem seed_time (hn : ComputableInPolyTime n ι encUnary) (hb : ComputableInPolyTime b ι encBool) :
    ComputableInPolyTime (fun x => seed (n x) (b x)) ι (encList encPos) := by
  have s := unary_add' hn (const 1)
  have p := (const 0 (encIn := ι) (encOut := encUnary)).prod hn
  exact cons' (const (0,0)) (cons' p (cons' (ComputableInPolyTime.ite hb p (s.prod s)) (const [])))

theorem select_time (hn : ComputableInPolyTime n ι encUnary)
    (hi : ComputableInPolyTime i ι encUnary) (hb : ComputableInPolyTime b ι encBool) :
    ComputableInPolyTime (fun x => select (n x) (i x) (b x)) ι (encList encPos) := by
  have p := unary_sub.comp (hn.prod (const 1))
  have s := unary_add' hn (const 1)
  exact cons' (hi.prod hi) (cons' (p.prod (ComputableInPolyTime.ite hb p hn))
    (cons' (ComputableInPolyTime.ite hb (hn.prod s) (s.prod s)) (const [])))

end General.Compressed.NandCode
