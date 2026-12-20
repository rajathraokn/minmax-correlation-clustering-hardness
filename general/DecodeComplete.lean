import DecodeSound

/-! Any given satisfying assignment has a single global encoding.
The same encoding recovers every block of mentioned variables. -/
namespace General.Compressed.ClauseField.Layout
open Cslib.Complexity Cslib.Logic.PL LineTest MvPolynomial Finset

variable {F S : Type} [Field F] [DecidableEq F] {m b w : ℕ} {φ : CNF ℕ}
    (L : Layout φ b m) (e : Fin b ↪ F) (t : Tags m ↪ F)
    (u : Read m ⊕ Fin w ↪ F) (r : S ↪ F) (disj : ∀ s j, r s ≠ u j)

theorem encode_solution (width : ∀ c ∈ φ, c.length ≤ 3) (σ : Solution φ) :
    ∃ P : Poly F (m+1), P.totalDegree ≤ proofDegree b m ∧
      (∀ x, L.equation e x (fun j => word P (L.location e t x j)) = 0) ∧
      ∀ v ∈ φ.vars, decide (word P (L.variablePoint e t v) = 1) = σ.val v := by
  let f := fun v => if σ.val v then (1 : F) else 0
  have hf (c) (hc : c ∈ φ) : term f c = 0 := by
    obtain ⟨l,hl,eq⟩ := (Clause.eval_eq_true_iff _ _).mp
      ((CNF.eval_eq_true_iff _ _).mp σ.property c hc)
    exact (term_zero _ _).mpr ⟨l,hl,by simp [f,eq]⟩
  let A := extend e (fun u : Address b m => f ((label φ u).getD 0))
  have agree : ∀ x ∈ φ.vars, L.assignment e A x = f x := by
    intro x hx
    simp [assignment,A,extend_at,L.retrieve x hx]
  have zero : ∀ x, (∀ i, x i ∈ sides e i) → eval x (L.selector e A) = 0 := by
    intro x hx
    obtain ⟨u,rfl⟩ := sides_cover e x hx
    rw [L.selector_grid e A u width]
    cases he : entry φ u with
    | none => rfl
    | some c =>
      have hc := entry_mem he
      exact (term_congr agree hc).trans (hf c hc)
  have nonempty (i : Fin m) : (sides e i).Nonempty :=
    ⟨_,sides_at e (fun _ : Fin m => ⟨0,L.positive⟩) i⟩
  obtain ⟨Q,hQ,hz⟩ := (grid_certificate (sides e) nonempty (L.selector e A)).mp zero
  have ha : A.totalDegree ≤ m*b := extend_degree e _
  have bound : ∀ i, (family A Q i).totalDegree ≤ selectorDegree (m*b) (m*b)
    | none => ha.trans (Nat.le_add_right _ _)
    | some i => (hQ i).trans (L.selector_degree e A ha)
  refine ⟨combine t (family A Q),?_,fun x => ?_,fun v hv => ?_⟩
  · simpa [Tags,proofDegree] using totalDegree_combine t _ bound
  · rw [L.packed_at,← L.equation_eval,hz,map_zero]
  · rw [word,variablePoint,eval_combine t.injective]
    change decide (L.assignment e A v = 1) = _
    rw [agree v hv]
    cases he : σ.val v <;> simp [f,he]

theorem decoder_complete (width : ∀ c ∈ φ, c.length ≤ 3) (σ : Solution φ) :
    ∃ f : Vec F (m+1) → F, ∀ req : Fin w → ℕ, (∀ i, req i ∈ φ.vars) →
      ∀ v, ∃ p, L.decodeBits e t u r disj req v p = some (outputBits req σ) ∧
        ∀ s z, f ((L.decoderNodes e t u r disj req).position v s z) = p (r s) z := by
  obtain ⟨P,hP,hx,bits⟩ := L.encode_solution e t width σ
  refine ⟨word P,fun req hreq v => ?_⟩
  let T := L.decoderNodes e t u r disj req
  let p := fun y z => word P (patch T.a T.k v y z)
  have read (i) : p (u i) 0 = word P ((L.withBits e t req).ask v.1 i) := by
    change word P ((L.withBits e t req).axis u v.1 (u i) +
      Forced.zeroAt u (u i) • line v.2 0) = _
    rw [Forced.forced_zero,zero_smul,add_zero,Forced.at_node]
  have ok : T.Accept v p := by
    refine ⟨width,fun s => patch_row P hP T.a T.k v _,patch_col P hP T.curve T.scale v 0,?_⟩
    change (L.withBits e t req).accept v.1 (fun i => p (u i) 0)
    rw [funext read]
    exact hx (tailPoint v.1)
  refine ⟨p,?_,fun _ _ => rfl⟩
  rw [decodeBits,ite_eq_left ok]
  congr 1
  funext i
  rw [localBits,read]
  exact bits _ (hreq i)

end General.Compressed.ClauseField.Layout
