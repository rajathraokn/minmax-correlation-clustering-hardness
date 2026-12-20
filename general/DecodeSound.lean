import DecodeNodes

/-! Reject arbitrary malformed local tables. The same list works for
every request and every choice of tables, including choices made after
seeing the point word. -/
namespace General.Compressed.ClauseField.Layout
open Cslib.Complexity Cslib.Logic.PL LineTest MvPolynomial Finset

variable {F S : Type} [Field F] [DecidableEq F] {m b w : ℕ} {φ : CNF ℕ}
    (L : Layout φ b m) (e : Fin b ↪ F) (t : Tags m ↪ F)
    (u : Read m ⊕ Fin w ↪ F) (r : S ↪ F) (disj : ∀ s j, r s ≠ u j)

noncomputable def decoderNodes (req : Fin w → ℕ) :=
  (L.withBits e t req).nodes u r disj

open scoped Classical in
noncomputable def decodeBits (req : Fin w → ℕ) (v : Tape F (m+1)) (p : F → F → F) :=
  if (L.decoderNodes e t u r disj req).Accept v p then some (localBits u p) else none

variable [Fintype F] [Fintype S] [Nonempty S]

theorem decoder_sound (width : ∀ c ∈ φ, c.length ≤ 3)
    {ε τ E : ℝ} (ht : 0 < τ)
    (test : LineTest.Weak (LineTest.code F (m+1) (proofDegree b m)) LineTest.line (LineTest.Low (proofDegree b m)) τ E)
    (sep : (proofDegree b m : ℝ) ≤ τ^2 / 2 * Fintype.card F)
    (far : ((proofDegree b m + 1 : ℕ) : ℝ) ≤ τ * Fintype.card F)
    (hrow : (proofDegree b m : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (hcol : ((proofDegree b m * Fintype.card (Read m ⊕ Fin w) : ℕ) : ℝ) /
      Fintype.card S ≤ ε*τ^2/12)
    (hbad : (errorDegree b m : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (he : E ≤ ε/2 * Fintype.card (LineTest.Seeds F (m+1)) * Fintype.card F)
    (f : Vec F (m+1) → F) :
    ∃ B : Finset (Solution φ), (B.card : ℝ) * τ^2 ≤ 2 ∧
      ∀ (req : Fin w → ℕ) (p : Tape F (m+1) → F → F → F),
        mass (fun v => Misses (outputBits req) B (L.decodeBits e t u r disj req v (p v)))
          (L.decoderNodes e t u r disj req).position (fun v s => p v (r s)) f ≤
        ε * Fintype.card (Tape F (m+1)) * Fintype.card S * Fintype.card F := by
  classical
  obtain ⟨B,hB,cover⟩ := common_list ht sep f (L.extract e t)
  refine ⟨B,hB,?_⟩
  intro req p
  let T := L.decoderNodes e t u r disj req
  let q := fun v => if T.Accept v (p v) then p v else fun _ _ => (0 : F)
  have rows (v s) : LineTest.Low (proofDegree b m) (q v (r s)) := by
    unfold q
    split
    · exact (by assumption : T.Accept v (p v)).2.1 s
    · exact ⟨0,by simp,by simp⟩
  have col (v) : LineTest.Low (proofDegree b m * Fintype.card (Read m ⊕ Fin w)) (fun z => q v z 0) := by
    by_cases h : T.Accept v (p v)
    · simpa only [q,h,ite_true] using h.2.2.1
    · simp only [q,h,ite_false]
      exact ⟨0,by simp,by simp⟩
  refine le_trans (le_of_eq ?_) (decode_mass 0 ht test sep far f _ B cover (outputBits req)
    (fun v => L.decodeBits e t u r disj req v (p v)) T.a T.k T.curve T.scale
    r r.injective T.generic q rows col ?_ hrow hcol hbad he)
  · unfold mass
    refine sum_congr rfl fun v _ => ?_
    by_cases h : T.Accept v (p v)
    · simp only [q,h,ite_true]
      rfl
    · have e0 : L.decodeBits e t u r disj req v (p v) = none := ite_eq_right h
      simp [e0,Misses]
  · intro P hP
    obtain ⟨R,hR,eq⟩ := L.identity_bits e t req u width P hP
    refine ⟨R,hR,fun v y hy agree => ?_⟩
    change (if T.Accept v (p v) then some (localBits u (p v)) else none) = some y at hy
    split at hy
    next h =>
      cases Option.some.inj hy
      rw [show q v = p v from ite_eq_left h] at agree
      exact eq v _ h.2.2.2 agree
    next => contradiction

end General.Compressed.ClauseField.Layout
