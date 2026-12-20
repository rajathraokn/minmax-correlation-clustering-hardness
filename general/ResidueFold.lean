import ScalarBits

/-! Bounded modular accumulation. The list stores the individual
terms. Each partial aggregate is a single residue, also for products. -/
namespace General.Compressed.Residues
open Turing.MultiTapeTM ComputableInPolyTime Finset

def sub (q x y : ℕ) := (x+q-y%q)%q
def add (q x y : ℕ) := (x+y)%q
def mul (q x y : ℕ) := x*y%q

def total (q n : ℕ) (f : ℕ → ℕ) :=
  ((List.range n).map f).foldl (add q) 0

def product (q n : ℕ) (f : ℕ → ℕ) :=
  ((List.range n).map f).foldl (mul q) (1%q)

def inverse (q x : ℕ) :=
  total q q fun i => if decide (mul q x i = 1) then i else 0

variable {q : ℕ} [NeZero q]

theorem cast_mod (u : ℕ) : ((u%q : ℕ) : ZMod q) = u := by
  rw [← ZMod.val_natCast,ZMod.natCast_zmod_val]

theorem cast_sub (x y : ℕ) : (sub q x y : ZMod q) = x - (y : ZMod q) := by
  have b := Nat.mod_lt y (NeZero.pos q)
  rw [sub,cast_mod,Nat.cast_sub (by omega),cast_mod,Nat.cast_add,ZMod.natCast_self,add_zero]

theorem cast_mul (x y : ℕ) : (mul q x y : ZMod q) = x * (y : ZMod q) := by
  rw [mul,cast_mod,Nat.cast_mul]

theorem cast_total (n : ℕ) (f : ℕ → ℕ) :
    (total q n f : ZMod q) = ∑ i ∈ range n, (f i : ZMod q) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil,add,cast_mod,Nat.cast_add,sum_range_succ,← ih]
    rfl

theorem cast_product (n : ℕ) (f : ℕ → ℕ) :
    (product q n f : ZMod q) = ∏ i ∈ range n, (f i : ZMod q) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    rw [product,List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
      List.foldl_cons,List.foldl_nil,cast_mul,prod_range_succ,← ih]
    rfl

theorem equal (a b : ℕ) : a % q = b % q ↔ (a : ZMod q) = b := by
  rw [← ZMod.val_natCast,← ZMod.val_natCast,ZMod.val_injective q |>.eq_iff]

omit [NeZero q] in

theorem cast_inverse [Fact q.Prime] (x : ℕ) : (inverse q x : ZMod q) = (x : ZMod q)⁻¹ := by
  have p := (Fact.out : q.Prime).one_lt
  have iff (i : ℕ) : decide (mul q x i = 1) = true ↔ (x : ZMod q) * i = 1 := by
    rw [decide_eq_true_eq,mul,← Nat.cast_mul,← Nat.cast_one (R := ZMod q),← equal,Nat.mod_eq_of_lt p]
  rw [inverse,cast_total]
  by_cases h : (x : ZMod q) = 0
  · simp [iff,h]
  let a := (x : ZMod q)⁻¹
  rw [sum_eq_single_of_mem a.val (mem_range.mpr a.val_lt)]
  · rw [ite_eq_left ((iff _).mpr (by rw [ZMod.natCast_zmod_val]; exact mul_inv_cancel₀ h)),
      ZMod.natCast_zmod_val]
  · intro j hj ne
    have no : ¬ decide (mul q x j = 1) = true := by
      intro yes
      have e : (j : ZMod q) = a := mul_left_cancel₀ h
        ((iff j).mp yes |>.trans (mul_inv_cancel₀ h).symm)
      exact ne ((ZMod.val_natCast_of_lt (mem_range.mp hj)).symm.trans (congrArg ZMod.val e))
    rw [ite_eq_right no,Nat.cast_zero]

variable {X : Type} {ι : X ↪ List Bool} {u a b n : X → ℕ} {f : X → ℕ → ℕ}

theorem sub_time (hu : ComputableInPolyTime u ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary) (hb : ComputableInPolyTime b ι encUnary) :
    ComputableInPolyTime (fun x => sub (u x) (a x) (b x)) ι encUnary :=
  unary_mod' (unary_sub.comp ((unary_add' ha hu).prod (unary_mod' hb hu))) hu

theorem mul_time (hu : ComputableInPolyTime u ι encUnary)
    (ha : ComputableInPolyTime a ι encUnary) (hb : ComputableInPolyTime b ι encUnary) :
    ComputableInPolyTime (fun x => mul (u x) (a x) (b x)) ι encUnary :=
  unary_mod' (unary_mul' ha hb) hu

theorem fold_time (op : ℕ → ℕ → ℕ → ℕ)
    (hop : ComputableInPolyTime (fun z : (ℕ × ℕ) × ℕ => op z.1.1 z.1.2 z.2)
      (encProd (encProd encUnary encUnary) encUnary) encUnary)
    (closed : ∀ q x y, 0 < q → op q x y < q)
    (hu : ComputableInPolyTime u ι encUnary) (pos : ∀ x, 0 < u x)
    (hn : ComputableInPolyTime n ι encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2) (encProd ι encUnary) encUnary)
    (ha : ComputableInPolyTime a ι encUnary) (init : ∀ x, a x < u x) :
    ComputableInPolyTime (fun x => ((List.range (n x)).map (f x)).foldl (op (u x)) (a x))
      ι encUnary := by
  refine foldlWith_inv (step := op) hu (mapWithInput (f := f) (unary_range' hn) hf)
    ha hop (fun x y => y < u x) init (fun x _ _ _ _ => closed _ _ _ (pos x))
    hu.polyBounded_length ?_
  intro x y h
  simpa using h.le

theorem total_time (hu : ComputableInPolyTime u ι encUnary) (pos : ∀ x, 0 < u x)
    (hn : ComputableInPolyTime n ι encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun x => total (u x) (n x) (f x)) ι encUnary := by
  have z := fst (encProd encUnary encUnary) encUnary
  exact fold_time add (unary_mod' (unary_add' z.snd' (snd _ _)) z.fst')
    (fun _ _ _ h => Nat.mod_lt _ h) hu pos hn hf (const 0) pos

theorem product_time (hu : ComputableInPolyTime u ι encUnary) (pos : ∀ x, 0 < u x)
    (hn : ComputableInPolyTime n ι encUnary)
    (hf : ComputableInPolyTime (fun z : X × ℕ => f z.1 z.2) (encProd ι encUnary) encUnary) :
    ComputableInPolyTime (fun x => product (u x) (n x) (f x)) ι encUnary := by
  have z := fst (encProd encUnary encUnary) encUnary
  exact fold_time mul (mul_time z.fst' z.snd' (snd _ _))
    (fun _ _ _ h => Nat.mod_lt _ h) hu pos hn hf (unary_mod' (const 1) hu)
    (fun x => Nat.mod_lt _ (pos x))

theorem inverse_time (hu : ComputableInPolyTime u ι encUnary) (pos : ∀ x, 0 < u x)
    (ha : ComputableInPolyTime a ι encUnary) :
    ComputableInPolyTime (fun x => inverse (u x) (a x)) ι encUnary := by
  have z := fst ι encUnary
  have i := snd ι encUnary
  unfold inverse
  exact total_time hu pos hu (ComputableInPolyTime.ite
    (decide_eq' (mul_time (hu.comp z) (ha.comp z) i) (const 1)) i (const 0))

end General.Compressed.Residues
