import StarInstall

/-! The two old proofs are fixed before sampling. The right proof needs
only ordinary labels. A missing projection always rejects. -/
namespace General.Compressed.StarGame
open Cslib.Complexity Cslib.Logic.PL Finset

section
variable {m : ℕ} (G : StarGame m) (T : ViewTest m) (ok : ℕ → Point → Bool)

def Complete : Prop :=
  ∀ i < T.tapes, ∀ y : Decoder.ValidView m ok i,
    ∃ (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height),
    ∀ j < T.slots, ∀ r < G.coins, ∀ s < G.reads,
      let a := l (G.query (i,j) r s)
      G.projection (i,j) r s a = some (f (G.center (i,j) r)) ∧
        G.value (i,j) r s a = some (T.answer i j y.val)

noncomputable def cost {i : ℕ} (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height)
    (S : Finset (Decoder.ValidView m ok i)) (j r s : ℕ) :=
  let a := l (G.query (i,j) r s)
  if G.projection (i,j) r s a = some (f (G.center (i,j) r))
    then Decoder.miss T j S (G.value (i,j) r s a) else 0

def Sound (L : ℕ) (δ : ℝ) : Prop :=
  ∀ i < T.tapes, ∀ (l : ℕ → Cube G.bits) (f : ℕ → Cube G.height),
    ∃ S : Finset (Decoder.ValidView m ok i), S.card ≤ L ∧
      (∑ j : Fin T.slots, ∑ r : Fin G.coins, ∑ s : Fin G.reads,
        G.cost T ok l f S j.val r.val s.val) ≤ δ * ((G.coins * T.slots * G.reads : ℕ) : ℝ)
end

variable {m : CNF ℕ → ℕ} {T : ∀ φ, ViewTest (m φ)} {loss : CNF ℕ → ℝ}
    (W : Wiring T loss) (G : ∀ φ, StarGame (m φ)) (A C : ℕ) (symbol : CNF ℕ → ℕ)
    (φ : CNF ℕ) (fit : (G φ).reads * (G φ).bits ≤ bitBudget A C φ)
    {ok : ℕ → Point → Bool}

include fit in
theorem project_yes (h : (G φ).Complete (W.test φ) ok) :
    (installed W G A C symbol φ).ProjectYes (W.test φ) ok ((G φ).reads * (G φ).bits) := by
  apply (star W G A C symbol φ fit).perfect (packs W G A C symbol φ fit)
  intro i hi y
  obtain ⟨l,f,hf⟩ := h i hi y
  refine ⟨l,fun v => some (f v),fun e s => ?_⟩
  obtain ⟨hp,hv⟩ := hf _ e.1.isLt _ e.2.isLt _ s.isLt
  refine ⟨hp,?_⟩
  exact ((G φ).output_iff (i,e.1.val) e.2.val s.val
    (l ((G φ).query (i,e.1.val) e.2.val s.val)) _).mpr ⟨by rw [hp]; rfl,hv⟩

end General.Compressed.StarGame
