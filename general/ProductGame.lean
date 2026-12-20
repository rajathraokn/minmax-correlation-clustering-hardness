import RepeatedSource
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.OfFn
import CslibFrontier.Computability.PCP.Approximation.LabelCover.Repetition

/-! Independent repetition of a projection game, with codes that concatenate
bit blocks. Repetition soundness is a separate, explicit hypothesis. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded

variable {α β : Type} {A C d j m : ℕ}

def joinBits (w : Fin j → Cube m) : Cube (j*m) := fun i =>
  w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

def splitBits (w : Cube (j*m)) : Fin j → Cube m := fun a b => w (finProdFinEquiv (a,b))

@[simp] theorem split_join (w : Fin j → Cube m) : splitBits (joinBits w) = w := by
  funext a b
  simp [splitBits,joinBits]

@[simp] theorem join_split (w : Cube (j*m)) : joinBits (splitBits w) = w := by
  funext i
  exact congrArg w (finProdFinEquiv.apply_symm_apply i)

theorem ofFn_blocks (w : Cube (j*m)) :
    List.ofFn w = (List.ofFn fun a : Fin j => List.ofFn (splitBits w a)).flatten := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext a
  apply congrArg List.ofFn
  funext b
  apply congrArg w
  apply Fin.ext
  simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]

def Code.blocks (L : Code α m) (j : ℕ) : Code (Fin j → α) (j*m) where
  put a := joinBits fun i => L.put (a i)
  get w i := L.get (splitBits w i)
  roundtrip a := by
    funext i
    simp [L.roundtrip _]

theorem product_size (G : Graph (α → β)) (j : ℕ) :
    (LabelCoverRepetition.pow j G).edges.length = G.edges.length ^ j ∧
    (LabelCoverRepetition.pow j G).vertices ≤ (G.vertices+1)^(2^j) ∧
    (G.WellFormed → (LabelCoverRepetition.pow j G).WellFormed) :=
  ⟨LabelCoverRepetition.length_edges_pow j G, LabelCoverRepetition.vertices_pow_le j G,
    LabelCoverRepetition.wellFormed_pow j⟩

/-- Input to the repetition step. Codes only need to encode one copy. -/
structure BaseGames (A C d : ℕ) where
  N : CNF ℕ → ℕ
  dim : CNF ℕ → ℕ
  left : CNF ℕ → Type
  right : CNF ℕ → Type
  dec : ∀ φ, DecidableEq (right φ)
  L : ∀ φ, Code (left φ) (dim φ)
  R : ∀ φ, Code (right φ) (dim φ)
  game : ∀ φ, Graph (left φ → right φ)
  large : ∀ φ, cutoffN A C ≤ N φ
  bits : ∀ φ, dim φ ≤ A * sourceG C (scale (N φ)) ^ C
  edges : ∀ φ, (game φ).edges.length ≤ (N φ)^d
  yes : ∀ φ, φ ∈ ThreeSAT → let _ := dec φ
                            ((game φ).toGraph projectionEval).Satisfiable
  no : ∀ φ, φ ∉ ThreeSAT → let _ := dec φ
                           1 - ((game φ).toGraph projectionEval).unsatVal ≤
                             1 / (sourceG C (scale (N φ)) : ℝ)

/-- The small-value parallel repetition estimate needed for these inputs.
CSLib's fixed-alphabet hardness theorem alone does not imply this estimate. -/
def BaseGames.SmallValue (S : BaseGames A C d) : Prop :=
  ∀ φ, let _ := S.dec φ
       let g := (sourceG C (scale (S.N φ)) : ℝ)
       let k := sourceRounds C
       1 - ((S.game φ).toGraph projectionEval).unsatVal ≤ 1 / g →
       1 - ((LabelCoverRepetition.pow k (S.game φ)).toGraph projectionEval).unsatVal ≤
         (4 / g)^(k/4)

set_option maxHeartbeats 800000 in
def BaseGames.repeat (S : BaseGames A C d) (sound : S.SmallValue) :
    Repeated A C (d * sourceRounds C) where
  N := S.N
  dim φ := sourceRounds C * S.dim φ
  left φ := Fin (sourceRounds C) → S.left φ
  right φ := Fin (sourceRounds C) → S.right φ
  dec φ := by
    let _ := S.dec φ
    infer_instance
  L φ := (S.L φ).blocks (sourceRounds C)
  R φ := (S.R φ).blocks (sourceRounds C)
  game φ := LabelCoverRepetition.pow (sourceRounds C) (S.game φ)
  large := S.large
  bits φ := by
    rw [Nat.mul_comm A, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (S.bits φ)
  edges φ := by
    rw [LabelCoverRepetition.length_edges_pow,Nat.pow_mul]
    exact Nat.pow_le_pow_left (S.edges φ) _
  yes φ h := by
    let _ := S.dec φ
    exact LabelCoverRepetition.satisfiable_pow _ (S.yes φ h)
  no φ h := by
    have low := S.no φ h
    have step := sound φ
    dsimp only at low step ⊢
    exact step low

end General.Compressed
