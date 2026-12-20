import LineSAT

/-! A mathematical outer verifier built from a system of local identities.
A view contains the sampled rows and a single column through the forced
nodes. The other column entries on the special slices are never used. -/
namespace General.Compressed.LineTest
open Cslib.Complexity Cslib.Logic.PL

variable {F S : Type} [Field F] {n d D I : ℕ} {φ : CNF ℕ}

/-- Algebraic data for the scalar test. No agreement or decoding
hypothesis occurs here. The residual is required only on the embedded
clauses and on points where the prescribed-node predicate holds. -/
structure Nodes (F S : Type) [Field F] (n d D I : ℕ) (φ : CNF ℕ) where
  a : Vec F n → F → Vec F n
  k : F → F
  r : S → F
  inject : Function.Injective r
  generic : ∀ s, k (r s) ≠ 0
  curve : ∀ u i, Low D (fun t => a u t i)
  scale : Low D k
  check : Vec F n → ({t : F // k t = 0} → F) → Prop
  encode : φ ∈ ThreeSAT → ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
    ∀ x, check x (fun t => word P (a x t.val))
  residual : (∀ c ∈ φ, c.length ≤ 3) → ∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d →
    ∃ (h : ℕ → F) (R : MvPolynomial (Fin n) F), R.totalDegree ≤ I ∧
      (∀ c ∈ φ, ∃ x : Vec F n, MvPolynomial.eval x R = ClauseField.term h c) ∧
      ∀ x, check x (fun t => word P (a x t.val)) → MvPolynomial.eval x R = 0

namespace Nodes
variable (N : Nodes F S n d D I φ)

def position (v : Tape F n) (s : S) (z : F) := patch N.a N.k v (N.r s) z

def Accept (v : Tape F n) (p : F → F → F) : Prop :=
  (∀ c ∈ φ, c.length ≤ 3) ∧
  (∀ s, Low d (p (N.r s))) ∧ Low (d*D) (fun t => p t 0) ∧
  N.check v.1 (fun t => p t.val 0)

theorem complete (yes : φ ∈ ThreeSAT) :
    ∃ f : Vec F n → F, ∀ v, ∃ p, N.Accept v p ∧
      ∀ s z, f (N.position v s z) = p (N.r s) z := by
  obtain ⟨P,hP,h⟩ := N.encode yes
  refine ⟨word P,fun v => ⟨fun t z => word P (patch N.a N.k v t z),
    ⟨yes.1,fun s => patch_row P hP N.a N.k v _,patch_col P hP N.curve N.scale v 0,?_⟩,
    fun _ _ => rfl⟩⟩
  have eq : (fun t : {t : F // N.k t = 0} => word P (patch N.a N.k v t.val 0)) =
      fun t => word P (N.a v.1 t.val) := by
    funext t
    simp [patch,t.property]
  rw [eq]
  exact h _

theorem robust [Fintype F] [DecidableEq F] [Fintype S] [Nonempty S]
    (no : φ ∉ ThreeSAT) (j : Fin n) {ε τ E : ℝ} (ht : 0 < τ)
    (test : Weak (code F n d) line (Low d) τ E)
    (sep : (d : ℝ) ≤ τ^2 / 2 * Fintype.card F)
    (far : ((d+1 : ℕ) : ℝ) ≤ τ * Fintype.card F)
    (hrow : (d : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (hcol : ((d*D : ℕ) : ℝ) / Fintype.card S ≤ ε*τ^2/12)
    (hbad : (I : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (he : E ≤ ε/2 * Fintype.card (Seeds F n) * Fintype.card F)
    (f : Vec F n → F) (p : Tape F n → F → F → F) (valid : ∀ v, N.Accept v (p v)) :
    (∑ v, ∑ s, ∑ z, hit (f (N.position v s z)) (p v (N.r s) z)) ≤
      ε * Fintype.card (Tape F n) * Fintype.card S * Fintype.card F := by
  refine sat_sound φ no (valid 0).1 j ht test sep far f N.a N.k N.curve N.scale
    N.r N.inject N.generic p (fun v => (valid v).2.1) (fun v => (valid v).2.2.1)
    ?_ hrow hcol hbad he
  intro P hP
  obtain ⟨h,R,hdeg,hcl,ev⟩ := N.residual (valid 0).1 P hP
  refine ⟨h,R,hdeg,hcl,fun v hv => ev _ ?_⟩
  have eq : (fun t : {t : F // N.k t = 0} => word P (N.a v.1 t.val)) =
      fun t => p v t.val 0 := funext fun t => hv t.val t.property
  rw [eq]
  exact (valid v).2.2.2

end Nodes
end General.Compressed.LineTest
