import LinePatch
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution

namespace General.Compressed.LineTest
open Polynomial
variable {F S U : Type} [Field F] {n d D : ℕ}

theorem Low.add {u v : F → F} (hu : Low d u) (hv : Low d v) :
    Low d (fun z => u z + v z) := by
  obtain ⟨P,hP,eP⟩ := hu
  obtain ⟨Q,hQ,eQ⟩ := hv
  exact ⟨P+Q,(natDegree_add_le _ _).trans (max_le hP hQ),fun z => by rw [eval_add,eP,eQ]⟩

theorem Low.scale {u : F → F} (hu : Low d u) (c : F) :
    Low d (fun z => u z * c) := by
  obtain ⟨P,hP,eP⟩ := hu
  exact ⟨P*C c,(natDegree_mul_le.trans (by rw [natDegree_C,Nat.add_zero]; exact hP)),
    fun z => by rw [eval_mul,eP,eval_C]⟩

theorem affine (b c : F) : Low 1 (fun z => b + z*c) :=
  Low.add ⟨C b,by simp,fun _ => eval_C⟩ (Low.scale ⟨X,natDegree_X_le,fun _ => eval_X⟩ c)

theorem substitute (P : MvPolynomial (Fin n) F) (hp : P.totalDegree ≤ d)
    (curve : F → Vec F n) (hc : ∀ i, Low D (fun z => curve z i)) :
    Low (d*D) (fun z => word P (curve z)) := by
  unfold Low at hc
  choose g hg eg using hc
  refine ⟨MvPolynomial.aeval g P,
    (MvPolynomial.natDegree_aeval_le_mul hg P).trans (Nat.mul_le_mul_right _ hp),fun z => ?_⟩
  rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
  simp only [eg,word]

theorem patch_row (P : MvPolynomial (Fin n) F) (hp : P.totalDegree ≤ d)
    (a : U → F → Vec F n) (k : F → F) (v : U × Seeds F n) (s : F) :
    Low d (fun z => word P (patch a k v s z)) := by
  have b (i : Fin n) : Low 1 (fun z => patch a k v s z i) := by
    have e : (fun z => patch a k v s z i) =
        fun z => (a v.1 s i + k s * v.2.1 i) + z * (k s * v.2.2 i) := by
      funext z
      simp only [patch,line,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      ring
    rw [e]
    exact affine _ _
  simpa only [Nat.mul_one] using substitute P hp (patch a k v s) b

theorem patch_col (P : MvPolynomial (Fin n) F) (hp : P.totalDegree ≤ d)
    {a : U → F → Vec F n} {k : F → F}
    (ha : ∀ u i, Low D (fun t => a u t i)) (hk : Low D k)
    (v : U × Seeds F n) (z : F) :
    Low (d*D) (fun t => word P (patch a k v t z)) :=
  substitute P hp (fun t => patch a k v t z)
    (fun i => (ha v.1 i).add (hk.scale (line v.2 z i)))

theorem node_diff {a : U → F → Vec F n} {k : F → F}
    (ha : ∀ u i, Low D (fun t => a u t i)) (hk : Low D k)
    (v : U × Seeds F n) (r : S → F) (P : MvPolynomial (Fin n) F)
    (hp : P.totalDegree ≤ d) (p : F → F → F) (rows : ∀ s, Low d (p (r s)))
    (col : Low (d*D) (fun t => p t 0))
    {t : F} (hzero : k t = 0) (hne : word P (a v.1 t) ≠ p t 0) :
    GridDiff r d (d*D) (fun s z => word P (patch a k v (r s) z)) (fun s => p (r s)) := by
  refine diff_of_node r (fun s z => word P (patch a k v s z)) p
    (fun s => ⟨patch_row P hp a k v (r s),rows s⟩) (t := t) ?_
    (patch_col P hp ha hk v 0) col
  simpa only [patch,hzero,zero_smul,add_zero] using hne

end General.Compressed.LineTest
