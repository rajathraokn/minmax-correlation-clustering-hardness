import LineCode
import LineRate

/-! A scalar table on a family of affine lines. Each constraint may
prescribe several special points outside the sampled slices. A nonzero
coefficient on every sampled slice suffices for exact reindexing. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F S U : Type} [Field F] {n : ℕ}

abbrev Seeds (F : Type) (n : ℕ) := Vec F n × Vec F n

def line (v : Seeds F n) (z : F) : Vec F n := v.1 + z • v.2

def Low (d : ℕ) (u : F → F) := ∃ P : F[X], P.natDegree ≤ d ∧ ∀ z, P.eval z = u z

theorem Low.sub {d : ℕ} {u v : F → F} (hu : Low d u) (hv : Low d v) :
    Low d (fun z => u z - v z) := by
  obtain ⟨P,hP,eP⟩ := hu
  obtain ⟨Q,hQ,eQ⟩ := hv
  exact ⟨P-Q,(natDegree_sub_le _ _).trans (max_le hP hQ),fun z => by rw [eval_sub,eP,eQ]⟩

theorem diff_of_node {d D : ℕ} (r : S → F) (u v : F → F → F)
    (rows : ∀ s, Low d (u (r s)) ∧ Low d (v (r s)))
    {t z : F} (node : u t z ≠ v t z)
    (col : Low D (fun a => u a z)) (col' : Low D (fun a => v a z)) :
    GridDiff r d D (fun s => u (r s)) (fun s => v (r s)) := by
  obtain ⟨P,hP,e⟩ := col.sub col'
  refine ⟨fun s => (rows s).1.sub (rows s).2, z,P,?_,hP,fun s => e (r s)⟩
  intro eq
  apply node
  exact sub_eq_zero.mp ((e t).symm.trans (by rw [eq,eval_zero]))

def move (a : U → S → Vec F n) (k : S → F) (hk : ∀ s, k s ≠ 0) (s : S) :=
  preserve fun u => affineSeed (k s) (hk s) (a u s)

def patch (a : U → S → Vec F n) (k : S → F) (v : U × Seeds F n) (s : S) (z : F) :
    Vec F n := a v.1 s + k s • line v.2 z

theorem patch_eq (a : U → S → Vec F n) (k : S → F) (hk : ∀ s, k s ≠ 0) :
    query (fun v : U × Seeds F n => line v.2) (move a k hk) = patch a k := by
  funext v s z
  change a v.1 s + k s • v.2.1 + z • k s • v.2.2 =
    a v.1 s + k s • (v.2.1 + z • v.2.2)
  rw [smul_add,smul_comm z,add_assoc]

variable [Fintype F] [DecidableEq F] [Fintype S] [Nonempty S] [Fintype U] [Nonempty U]

theorem patch_sound (j : Fin n) {d D H : ℕ} {ε τ E : ℝ} (ht : 0 < τ)
    (test : Weak (code F n d) line (Low d) τ E)
    (sep : (d : ℝ) ≤ τ^2 / 2 * Fintype.card F)
    (far : ((d+1 : ℕ) : ℝ) ≤ τ * Fintype.card F)
    (f : Vec F n → F) (a : U → S → Vec F n) (k : S → F) (hk : ∀ s, k s ≠ 0)
    (p : U × Seeds F n → S → F → F) (hp : ∀ v s, Low d (p v s))
    {r : S → F} (hr : Function.Injective r) (active : U × Seeds F n → Prop)
    (diff : ∀ g ∈ heavy (code F n d) f τ, ∃ bad : Finset (U × Seeds F n), bad.card ≤ H ∧
      ∀ v, active v → v ∉ bad →
        GridDiff r d D (fun s z => g (patch a k v s z)) (p v))
    (hrow : (d : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (hcol : (D : ℝ) / Fintype.card S ≤ ε*τ^2/12)
    (hbad : (H : ℝ) / Fintype.card (U × Seeds F n) ≤ ε*τ^2/12)
    (he : E ≤ ε/2 * Fintype.card (Seeds F n) * Fintype.card F) :
    mass active (patch a k) p f ≤
      ε * Fintype.card (U × Seeds F n) * Fintype.card S * Fintype.card F := by
  have b := sound (test.extra (U := U)) ht (code_sep sep) f _
    (far_monomial j far) (move a k hk) p hp hr active
    (d := d) (D := D) (H := H) (by rw [patch_eq]; exact diff)
  rw [patch_eq] at b
  unfold gridCost at b
  rw [← mul_assoc (H : ℝ)] at b
  refine normalize _ _ _ _ _ _ _ _ _ _ ht (by positivity) (by positivity)
    (by positivity) hrow hcol hbad ?_ b
  rw [Fintype.card_prod,Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

end General.Compressed.LineTest
