import Wiring
import ArithmeticWire
import PowerSpec
import PowerTime
import WalkLength

/-! Regularity with additive error at most 1/(r+1). All degrees use the
same arithmetic family, even on singleton and empty fibers. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

noncomputable section

/-- Package the fixed data so that evaluating the huge constant degree
is unnecessary during conversion checking. -/
structure WalkFamily where
  degree : ℕ
  step : Step
  expansion : ℝ
  length : ℕ
  pos : 0 < degree
  nonneg : 0 ≤ expansion
  halves : expansion^length ≤ 1 / 2
  numbered : Numbered degree step expansion
  poly : ComputableInPolyTime step encStep encPos

opaque arithmeticWalk : WalkFamily :=
  let h := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ) < 1 / 2) expansion_lt_one
  ⟨baseDegree,baseStep,baseExpansion,Classical.choose h,base_pos,expansion_nonneg,
   (Classical.choose_spec h).le,base_numbered,baseStep_poly⟩

def wireDegree (r : ℕ) := arithmeticWalk.degree ^ walkLength arithmeticWalk.length r
def wireStep (r : ℕ) := powered arithmeticWalk.degree arithmeticWalk.step (walkLength arithmeticWalk.length r)
def degreeExponent := Nat.log 2 (arithmeticWalk.degree^arithmeticWalk.length)+1

theorem wireDegree_bound (r : ℕ) : wireDegree r ≤ ((r+1)*2)^degreeExponent :=
  walk_degree_bound arithmeticWalk.degree arithmeticWalk.length r

theorem wire_numbered (r : ℕ) : Numbered (wireDegree r) (wireStep r) (1 / ((r : ℝ)+1)) := by
  intro n
  obtain ⟨G,h,e⟩ := powered_numbered arithmeticWalk.numbered (walkLength arithmeticWalk.length r) n
  exact ⟨G,h.trans (walk_error arithmeticWalk.nonneg arithmeticWalk.halves r),e⟩

variable {m r : CNF ℕ → ℕ} (T : ∀ φ, ViewTest (m φ))
    (rate : ComputableInPolyTime r encCNF encUnary)

def regularWiring
    (tapes : ComputableInPolyTime (fun φ => (T φ).tapes) encCNF encUnary)
    (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary)
    (query : ComputableInPolyTime (fun z : CNF ℕ × Pos => (T z.1).atPos z.2)
      (encProd encCNF encPos) encUnary)
    (hr : ComputableInPolyTime r encCNF encUnary) :
    Wiring T (fun φ => 1 / ((r φ : ℝ)+1)) where
  degree φ := wireDegree (r φ)
  turn φ := (T φ).rotate (wireStep (r φ))
  positive _ := Nat.pow_pos arithmeticWalk.pos
  cost := degree_poly arithmeticWalk.pos (walkLength_poly arithmeticWalk.length hr)
    (walk_budget arithmeticWalk.degree arithmeticWalk.length hr)
  time := ViewTest.rotate_poly (step := fun φ => wireStep (r φ)) T tapes slots query
    (powered_poly arithmeticWalk.pos arithmeticWalk.poly
    (walkLength_poly arithmeticWalk.length hr) (walk_budget arithmeticWalk.degree arithmeticWalk.length hr))
  graph φ := (T φ).rotate_realizes (wire_numbered (r φ))

namespace LocalVerifier

variable {A C : ℕ} {δ : CNF ℕ → ℝ} (V : LocalVerifier A C δ)

def regularize (hr : ComputableInPolyTime r encCNF encUnary) :
    LocalVerifier A C (fun φ => δ φ + 1 / ((r φ : ℝ)+1)) :=
  V.wired (regularWiring V.test V.tapes V.slots V.query hr)

theorem regularized_slots (φ : CNF ℕ) :
    ((V.regularize rate).test φ).slots ≤ (V.test φ).slots * ((r φ+1)*2)^degreeExponent :=
  Nat.mul_le_mul_left _ (wireDegree_bound (r φ))

end LocalVerifier
end
end General.Compressed
