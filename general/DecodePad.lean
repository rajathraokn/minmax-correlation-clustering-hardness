import ScanProgram

/-! List padding needs a local witness on each tape, even on NO
instances. With no empty clause the first slope equals the activation
polynomial everywhere. One free literal therefore solves the equation. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open LineTest MvPolynomial Finset

def usable (φ : CNF ℕ) :=
  widthOK φ && φ.all fun c => decide (1 ≤ c.length)

theorem usable_time : ComputableInPolyTime usable encCNF encBool := by
  let e := encList (encProd encNat encBool)
  exact bool_and' widthOK_time (allWithInput
    (test := fun (_ : CNF ℕ) (c : Clause ℕ) => decide (1 ≤ c.length))
    (list := fun φ => φ) (show ComputableInPolyTime (fun φ => φ) encCNF (encList e) from id')
    (unary_le' (const 1) (length_list' (snd encCNF e))))

variable {φ : CNF ℕ}

theorem usable_iff : usable φ = true ↔ (∀ c ∈ φ, c.length ≤ 3) ∧ ∀ c ∈ φ, 1 ≤ c.length := by
  simp [usable,widthOK,List.all_eq_true]

theorem usable_yes (yes : φ ∈ ThreeSAT) : usable φ = true := by
  refine usable_iff.mpr ⟨yes.1,fun c hc => ?_⟩
  obtain ⟨σ,hσ⟩ := yes.2
  obtain ⟨l,hl,_⟩ := (Clause.eval_eq_true_iff _ _).mp ((CNF.eval_eq_true_iff _ _).mp hσ c hc)
  exact List.length_pos_of_mem hl

variable {F S : Type} [Field F] {m b q s : ℕ}

theorem Layout.local_equation (L : Layout φ b m) (e : Fin b ↪ F)
    (ok : usable φ = true) (x : Vec F m) :
    ∃ z, L.equation e x z = 0 := by
  have act : extend e (fun y : Address b m => coeff (slot φ 0 y)) = active φ m e := by
    unfold active
    congr 1
    funext y
    unfold slot
    cases he : entry φ y with
    | none => rfl
    | some c =>
      have h := (usable_iff.mp ok).2 c (entry_mem he)
      cases c with
      | nil => simp at h
      | cons => rfl
  let A := eval x (active φ m e)
  let C := eval x (extend e (fun y : Address b m => bias (slot φ 0 y)))
  refine ⟨Sum.elim (fun _ => -C / A) (fun _ => 0),?_⟩
  rw [equation]
  simp only [Sum.elim_inr,mul_zero,sum_const_zero,sub_zero]
  by_cases h : A = 0
  · exact mul_eq_zero_of_left h _
  · apply mul_eq_zero_of_right
    apply prod_eq_zero (i := (0 : Fin 3)) (mem_univ _)
    rw [act]
    change A * (-C / A) + C = 0
    rw [mul_div_cancel₀ _ h,neg_add_cancel]

theorem forced_local {J : Type} [Fintype J] [DecidableEq J] {n d I : ℕ}
    (T : Forced F J n d I φ) (u : J ↪ F) (r : S ↪ F) (hr : ∀ i j, r i ≠ u j)
    (width : ∀ c ∈ φ, c.length ≤ 3) (hd : 1 ≤ d)
    (v : Tape F n) (ok : ∃ z, T.accept v.1 z) :
    ∃ p, (T.nodes u r hr).Accept v p := by
  obtain ⟨z,hz⟩ := ok
  let P := Lagrange.interpolate univ u z
  have low : P.natDegree ≤ Fintype.card J := by
    apply Polynomial.natDegree_le_of_degree_le
    rw [← card_univ]
    exact (Lagrange.degree_interpolate_lt _ u.injective.injOn).le
  refine ⟨fun y _ => P.eval y,width,fun i =>
    ⟨Polynomial.C (P.eval (r i)),by simp,by simp [Forced.nodes]⟩,
    ⟨P,low.trans (Nat.le_mul_of_pos_left _ hd),fun _ => rfl⟩,?_⟩
  change T.accept v.1 (fun i => P.eval (u i))
  have eq : (fun i => P.eval (u i)) = z :=
    funext fun i => Lagrange.eval_interpolate_at_node _ u.injective.injOn (mem_univ i)
  rwa [eq]

private theorem cast_local {n d I D D' : ℕ} (T : Nodes F S n d D I φ)
    (e : D = D') (v : Tape F n) (h : ∃ p, T.Accept v p) :
    ∃ p, (show Nodes F S n d D' I φ from e ▸ T).Accept v p := by
  subst D'
  exact h

theorem Layout.local_table (L : Layout φ b m) (e : Fin q ↪ F)
    (hb : b ≤ q) (h : 3+m+s ≤ q) (ok : usable φ = true) (v : Tape F (m+1)) :
    ∃ p, (L.nodes e hb h).Accept v p := by
  unfold Layout.nodes
  apply cast_local
  apply forced_local _ _ _ _ (usable_iff.mp ok).1 (by unfold proofDegree; omega)
  exact L.local_equation _ ok (tailPoint v.1)

theorem local_padding (k A C : ℕ) (ok : usable φ = true)
    (i : ℕ) (hi : i < (outerTable k A C φ).test.tapes) :
    ∃ y : Cube (width (modulus k A C φ)), (outerTable k A C φ).check i (List.ofFn y) = true := by
  let B := outerTable k A C φ
  let v := B.tape.symm ⟨i,hi⟩
  have h := padded_four A C φ
  have size := paddedSize_length A C φ
  have b := scalar_bounds k h
  obtain ⟨p,hp⟩ := (layout φ h size).local_table (ZMod.finEquiv _).toEquiv.toEmbedding
    b.1 b.2.1 ok v
  refine ⟨B.pack p,?_⟩
  have eq := B.check_at v (List.ofFn (B.pack p))
  rw [B.view_id] at eq
  have res := eq.mpr hp
  unfold v at res
  rwa [Equiv.apply_symm_apply] at res

end General.Compressed.ClauseField
