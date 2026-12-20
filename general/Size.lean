import Game

namespace General

variable {α β γ : Type} {R : ℕ}

private theorem length_flat {A B : Type} (l : List A) (f : A → List B) (n : ℕ)
    (h : ∀ a, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,h,Nat.add_mul,Nat.add_comm]

/-- Every input coordinate specifies a center bit and an optional unique
leaf at which that bit flips. This counts legal tests without enumerating
all Boolean matrices. -/
theorem tests_count [Fintype α] (k : (α → Bool) → ℕ) (u : ℕ) (R : ℕ) :
    (tests R k u).length ≤ (2*R+4)^Fintype.card α := by
  classical
  let row (z : Trial α R) (a : α) : Bool × Option (Fin (R+1)) :=
    (z.val.1 a, if h : ∃ i, z.val.2 i a ≠ z.val.1 a then some h.choose else none)
  have readBit (z : Trial α R) (a : α) (i : Fin (R+1)) :
      z.val.2 i a = if (row z a).2 = some i then !(row z a).1 else (row z a).1 := by
    dsimp [row]
    split_ifs with h he
    · have eq := Option.some.inj he
      subst i
      exact Bool.eq_not_of_ne h.choose_spec
    · exact z.property _ i (fun eq => he (congrArg some eq)) a h.choose_spec
    · contradiction
    · exact Classical.byContradiction fun hi => h ⟨i,hi⟩
  have inj : Function.Injective row := by
    intro x y he
    apply Subtype.ext
    apply Prod.ext
    · exact funext fun a => congrArg Prod.fst (congrFun he a)
    · funext i a
      rw [readBit x a i,readBit y a i,he]
  let _ := Fintype.ofFinite (Trial α R)
  have count := Fintype.card_le_of_injective row inj
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,show 2*(R+1+1) = 2*R+4 by omega] at count
  unfold tests all
  rw [List.length_map,Finset.length_toList]
  exact count

def wires (R : ℕ) := (2*R+1)*2
def frameSize (R : ℕ) := (R+1)*(wires R + 1)+1
def testSize (R : ℕ) := wires R + (R+1)*(wires R + 1)

theorem wire_length (a b : Node) : (wire R a b).length = wires R := by
  unfold wire
  rw [length_flat _ _ 2 (fun _ => rfl),List.length_range]
  rfl

theorem compiler_length (E : Eqns) (T : List (Test R)) :
    (compile R E T).length = frameSize R + E.length * wires R + T.length * testSize R := by
  have hf : (frame R).length = frameSize R := by
    unfold frame
    rw [List.length_cons,length_flat _ _ (wires R + 1) (fun _ => by rw [List.length_cons,wire_length]),
      List.length_range]
    rfl
  have ht (t : Test R) : (emit t).length = testSize R := by
    unfold emit
    rw [List.length_append,wire_length,
      length_flat _ _ (wires R + 1) (fun _ => by rw [List.length_cons,wire_length]),
      List.length_finRange]
    rfl
  unfold compile
  rw [List.length_append,List.length_append,hf,
    length_flat _ _ (wires R) (fun _ => wire_length _ _),length_flat _ _ _ ht]

private theorem flat_bound {A B : Type} (l : List A) (f : A → List B) (n : ℕ)
    (h : ∀ a, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

private theorem all_length (α : Type) [Fintype α] :
    (all α).length = Fintype.card α := by
  unfold all
  rw [Finset.length_toList]
  exact @Fintype.card_congr α α (Fintype.ofFinite α) _ (Equiv.refl α)

/-- Edge records before discarding duplicates, for arbitrary alphabets and R.
This is a combinatorial size bound. Encoding length also depends on the names. -/
theorem output_bound [Fintype β] [Fintype γ] (R : ℕ) (G : LC β γ) :
    (reduce R G).length ≤ frameSize R +
      G.edges.length * (4 + 2^Fintype.card γ) * wires R +
      G.edges.length * ((2*R+4)^Fintype.card β + (2*R+4)^Fintype.card γ) * testSize R := by
  classical
  unfold reduce
  rw [compiler_length]
  refine Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    (Nat.mul_le_mul_right _ ?_)
  · apply flat_bound
    intro e
    simp only [equations,pins,List.length_append,List.length_map,all_length,
      Fintype.card_fun,Fintype.card_bool]
    exact le_rfl
  · apply flat_bound
    intro e
    rw [checks,List.length_append]
    exact Nat.add_le_add (tests_count _ _ _) (tests_count _ _ _)

end General
