import PadGame
import RunRoot

namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded

variable {α β : Type} {A C d N m : ℕ}

theorem code_exists [Fintype α] [Nonempty α] (size : Fintype.card α ≤ 2^m) :
    Nonempty (Code α m) := by
  obtain ⟨f⟩ : Nonempty (α ↪ Cube m) :=
    Function.Embedding.nonempty_of_card_le (by rw [cube_card]; exact size)
  exact ⟨f,Function.invFun f,Function.leftInverse_invFun f.injective⟩

/-- Sufficient padding for a fixed choice of source constants. -/
def cutoffN (A C : ℕ) := 2^(2^(2*(sourceThreshold A C)^2 + 1))

theorem cutoffN_four (A C : ℕ) : 4 ≤ cutoffN A C :=
  Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ 2^(2*(sourceThreshold A C)^2 + 1) from
    Nat.pow_le_pow_right (n := 2) (by decide) (Nat.succ_le_succ (Nat.zero_le _)))

/-- The assumptions here concern the product game before alphabet padding.
They still require a uniform PCP and the small-value repetition bound. -/
structure Repeated (A C d : ℕ) where
  N : CNF ℕ → ℕ
  dim : CNF ℕ → ℕ
  left : CNF ℕ → Type
  right : CNF ℕ → Type
  dec : ∀ φ, DecidableEq (right φ)
  L : ∀ φ, Code (left φ) (dim φ)
  R : ∀ φ, Code (right φ) (dim φ)
  game : ∀ φ, Graph (left φ → right φ)
  large : ∀ φ, cutoffN A C ≤ N φ
  bits : ∀ φ, dim φ ≤ A * sourceRounds C * sourceG C (scale (N φ)) ^ C
  edges : ∀ φ, (game φ).edges.length ≤ (N φ)^d
  yes : ∀ φ, φ ∈ ThreeSAT → let _ := dec φ
                            ((game φ).toGraph projectionEval).Satisfiable
  no : ∀ φ, φ ∉ ThreeSAT → let _ := dec φ
                           1 - ((game φ).toGraph projectionEval).unsatVal ≤
                             (4 / (sourceG C (scale (N φ)) : ℝ))^(sourceRounds C/4)

theorem Repeated.four (S : Repeated A C d) (φ : CNF ℕ) : 4 ≤ S.N φ :=
  (cutoffN_four A C).trans (S.large φ)

def Repeated.source (S : Repeated A C d) : Source d where
  N := S.N
  dim := S.dim
  game φ := padGame (S.L φ) (S.R φ) (S.game φ)
  pos φ := (by decide : 2 ≤ 4).trans (S.four φ)
  dim_le φ := (S.bits φ).trans (source_scale_large (S.large φ)).2.2.1
  edges φ := by rw [pad_length]; exact S.edges φ
  yes φ h := by
    let _ := S.dec φ
    rw [← ConstraintGraph.unsatVal_eq_zero_iff,pad_value,ConstraintGraph.unsatVal_eq_zero_iff]
    exact S.yes φ h
  no φ h := by
    let _ := S.dec φ
    rw [SoundAt,pad_value]
    exact lt_of_le_of_lt (S.no φ h) (source_scale_large (S.large φ)).2.2.2

end General.Compressed
