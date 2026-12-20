import SingleCopy

/-! A random tape indexes one local view. The verifier reads q proof positions.
Every m-bit left label selects a view. Repetitions of a query count separately. -/
namespace General.Compressed

structure ViewTest (m : ℕ) where
  tapes : ℕ
  slots : ℕ
  query : ℕ → ℕ → ℕ
  answer : ℕ → ℕ → Cube m → Cube m

namespace ViewTest
variable {m : ℕ} (T : ViewTest m)

def arc (i j : ℕ) : Link m := ⟨i,T.query i j,T.answer i j⟩

def edges : List (Link m) :=
  (List.range T.tapes).flatMap fun i => (List.range T.slots).map (T.arc i)

def game : Instance m := ⟨T.edges.foldl (fun n e => max n (max e.src e.dst + 1)) 0, T.edges⟩

def Perfect : Prop :=
  ∃ (proof view : ℕ → Cube m), ∀ i < T.tapes, ∀ j < T.slots,
    T.answer i j (view i) = proof (T.query i j)

def hits (proof : ℕ → Cube m) (i : ℕ) (x : Cube m) : ℕ :=
  ((List.range T.slots).filter fun j => decide (T.answer i j x = proof (T.query i j))).length

def Robust (δ : ℝ) : Prop :=
  ∀ (proof view : ℕ → Cube m),
    (((List.range T.tapes).map fun i => T.hits proof i (view i)).sum : ℝ) ≤
      δ * (T.tapes * T.slots : ℕ)

end ViewTest
end General.Compressed
