import GridProof
import GridSize

/-! The three literal reads use the assignment tag. The other m
reads use the quotient tags. The first 3+m field elements index the
prescribed points. Use any positive number of the remaining slices. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL

variable {F : Type} [Field F] {m b q s N : ℕ} {φ : CNF ℕ}

def tagIndex (m : ℕ) : Tags m ↪ Read m where
  toFun := fun
    | none => .inl 0
    | some i => .inr i
  inj' := by rintro (_|i) (_|j) <;> simp

def marked (e : Fin q ↪ F) (h : 3+m ≤ q) : Read m ↪ F :=
  finSumFinEquiv.toEmbedding.trans ((Fin.castLEEmb h).trans e)

def ordinary (e : Fin q ↪ F) (h : 3+m+s ≤ q) : Fin s ↪ F :=
  (show Fin s ↪ Fin q from
    ⟨fun i => ⟨3+m+i.val,by omega⟩,fun i j he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))⟩).trans e

omit [Field F] in
theorem separate (e : Fin q ↪ F) (h : 3+m+s ≤ q) (i : Fin s) (j : Read m) :
    ordinary e h i ≠ marked e (by omega : 3+m ≤ q) j := by
  intro he
  have eq := congrArg Fin.val (e.injective he)
  change 3+m+i.val = (finSumFinEquiv j).val at eq
  have := (finSumFinEquiv j).isLt
  omega

noncomputable def Layout.nodes (L : Layout φ b m) (e : Fin q ↪ F)
    (hb : b ≤ q) (h : 3+m+s ≤ q) :
    Nodes F (Fin s) (m+1) (proofDegree b m) (3+m) (errorDegree b m) φ := by
  let t := marked e (by omega : 3+m ≤ q)
  let V := L.forced ((Fin.castLEEmb hb).trans e) ((tagIndex m).trans t)
  have hc : Fintype.card (Read m) = 3+m := by simp [Read]
  exact hc ▸ V.nodes t (ordinary e h) (separate e h)

/-- The only size information needed about the formula is the
length of its actual encoding. Repeated literals cost separate slots. -/
noncomputable def gridNodes (φ : CNF ℕ) (large : 4 ≤ N) (size : (encCNF φ).length ≤ N)
    (e : Fin q ↪ F) (hb : side N ≤ q) (hs : 3+dim N+s ≤ q) :
    Nodes F (Fin s) (dim N+1) (proofDegree (side N) (dim N)) (3+dim N)
      (errorDegree (side N) (dim N)) φ :=
  (layout φ large size).nodes e hb hs

omit [Field F] in
theorem tape_count (large : 4 ≤ N) [Fintype F] {a : ℕ}
    (hq : Fintype.card F ≤ (side N)^a) :
    Fintype.card (Tape F (dim N+1)) ≤ N^(18*a) := by
  have p := point_count large hq
  simp only [Tape,Vec,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  exact (Nat.mul_le_mul p (Nat.mul_le_mul p p)).trans_eq (by ring)

end General.Compressed.ClauseField
