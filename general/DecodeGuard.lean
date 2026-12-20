import DecodePad
import DecodeBudget
import ProjectData

/-! Reject malformed and empty clauses before decoding a local table.
On this branch the list length is zero, so list extension is vacuous. -/
namespace General.Compressed.ClauseField
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def checked {m n : ℕ} (ok : Bool) (I : Inner m n) : Inner m n :=
  { I with decode := fun z r x => if ok then I.decode z r x else none }

theorem checked_true {m n : ℕ} (I : Inner m n) : checked true I = I := rfl

def checkMachine {A C : ℕ} {m : CNF ℕ → ℕ} {I : ∀ φ, Inner (m φ) (bitBudget A C φ)}
    (M : InnerMachine I) : InnerMachine (fun φ => checked (usable φ) (I φ)) where
  coins := M.coins
  reads := M.reads
  symbol := M.symbol
  width := M.width
  query := M.query
  read := M.read
  read_time := M.read_time
  read_eq := M.read_eq
  check z := if usable z.1.1 then M.check z else false
  check_time := ComputableInPolyTime.ite
    (usable_time.comp (fst encInner (encProd encPoint encPoint)).fst') M.check_time (const false)
  check_eq φ p r x a := by
    simp only [checked,M.check_eq]
    cases usable φ <;> simp

theorem reject_sound {m n : ℕ} (D : Decoder m n) (T : ViewTest m)
    (ok : ℕ → Point → Bool) (t : ℕ) (fail : ∀ z r x, D.decode z r x = none) :
    D.ProjectSound T ok 0 (1 / (t : ℝ)) := by
  classical
  intro i _ q x
  refine ⟨∅,le_rfl,?_⟩
  have none (z r s a b) : D.project z r s a b = none := by simp [Decoder.project,fail]
  simp only [none,Decoder.miss,true_or,ite_true,Finset.sum_const_zero]
  positivity

noncomputable abbrev BlockPlan := OnePassPlan scalarPower 514 1680

set_option exponentiation.threshold 1700
set_option maxHeartbeats 1300000

structure BlockData {K d b : ℕ} (P : OnePassPlan K d b)
    {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ} (V : OuterTest m δ) where
  I : ∀ φ, Inner (m φ) (bitBudget P.A P.C φ)
  machine : InnerMachine I
  pos : ∀ φ, 0 < (I φ).coins ∧ 0 < (I φ).reads
  symbol : ∀ φ, (I φ).symbol = P.bitsNeeded m φ
  block : ∀ φ, (I φ).width ≤ (Nat.log 2 (P.size φ))^b
  yes : ∀ φ, φ ∈ ThreeSAT →
    ((P.links V).install I φ).ProjectYes
      ((P.links V).test φ)
      (V.accept φ) (I φ).width
  no : ∀ φ, usable φ = true → φ ∉ ThreeSAT →
    ((P.links V).install I φ).ProjectSound
      ((P.links V).test φ)
      (V.accept φ) ((side (P.size φ ^ 2))^257)
        (1 / (Nat.log 2 (P.size φ) : ℝ))

noncomputable abbrev BlockDecoder (P : BlockPlan) := BlockData P (verifiedOuter P.A P.C)

variable (P : BlockPlan)

namespace BlockDecoder
variable {P} (S : BlockDecoder P)

noncomputable def data : DecoderData P where
  m := scalarWidth P.A P.C
  δ φ := 1 / (side (paddedSize P.A P.C φ) : ℝ)
  V := verifiedOuter P.A P.C
  width φ := ((verifiedView P).width φ).trans
    (Nat.pow_le_pow_right (by have := P.logN_large φ; omega) (compiler_le _))
  error _ := le_rfl
  I φ := checked (usable φ) (S.I φ)
  machine := checkMachine S.machine
  pos := S.pos
  symbol := S.symbol
  block := S.block
  L φ := if usable φ then (side (P.size φ ^ 2))^257 else 0
  length φ := by
    split
    · exact (inner_budget P φ).1
    · exact Nat.zero_le _

private def Admits {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ} (V : OuterTest m δ) (φ : CNF ℕ) :=
  ∀ i < (V.test φ).tapes, ∃ y : Cube (m φ), V.accept φ i (List.ofFn y) = true

private theorem to_links {K d b : ℕ} (plan : OnePassPlan K d b)
    {m : CNF ℕ → ℕ} {δ : CNF ℕ → ℝ} (V : OuterTest m δ) (φ : CNF ℕ) (h : Admits V φ) :
    ∀ i < ((plan.links V).test φ).tapes, ∃ y : Cube (m φ), V.accept φ i (List.ofFn y) = true := h

private theorem admits_outer (a A C : ℕ)
    (test : ∀ φ, LineHyp a (paddedSize A C φ)) (φ : CNF ℕ) (ok : usable φ = true) :
    Admits (uniformOuter a A C test) φ := by
  intro i hi
  exact local_padding (5+a*2) A C ok i hi

theorem pad (φ : CNF ℕ) (ok : usable φ = true) :
    ∀ i < ((P.links (verifiedOuter P.A P.C)).test φ).tapes, ∃ y : Cube (scalarWidth P.A P.C φ),
      (verifiedOuter P.A P.C).accept φ i (List.ofFn y) = true :=
  to_links P (verifiedOuter P.A P.C) φ
    (admits_outer 128 P.A P.C (fun φ => scalar_sound (padded_four P.A P.C φ) le_rfl) φ ok)

noncomputable def ingredients : Ingredients P := by
  apply S.data.ofProjection
  · intro φ h
    have e : (P.links S.data.V).install S.data.I φ =
        (P.links S.data.V).install S.I φ := by
      unfold Wiring.install
      simp only [data,usable_yes h,checked_true]
    rw [e]
    exact S.yes φ h
  · intro φ h
    by_cases ok : usable φ = true
    · have e : (P.links S.data.V).install S.data.I φ =
          (P.links S.data.V).install S.I φ := by
        unfold Wiring.install
        simp only [data,ok,checked_true]
      rw [e,show S.data.L φ = _ from ite_eq_left ok]
      exact S.no φ ok h
    · rw [show S.data.L φ = 0 from ite_eq_right ok]
      apply reject_sound
      intro z r x
      exact ite_eq_right ok
  · intro φ _
    by_cases ok : usable φ = true
    · exact Or.inr (pad (P := P) φ ok)
    · exact Or.inl (ite_eq_right ok)

theorem source (build : ∀ P : BlockPlan, Nonempty (BlockDecoder P)) :
    ∃ A C, Nonempty (SingleCopy A C) :=
  one_pass_source scalarPower 514 1680 fun P => (build P).map ingredients

end BlockDecoder
end General.Compressed.ClauseField
