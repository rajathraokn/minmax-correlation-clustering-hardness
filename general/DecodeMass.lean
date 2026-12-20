import DecodeList

/-! A heavy polynomial with an identically zero residual decodes to a
listed solution. Every other polynomial can pass the local equation
only on the zero set of its residual, unless a forced node disagrees. -/
namespace General.Compressed.LineTest
open Finset Cslib.Complexity Cslib.Logic.PL

variable {F S W Y : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype S] [Nonempty S]
  {n d D I : ℕ}

def Misses (out : W → Y) (B : Finset W) (localOut : Option Y) : Prop :=
  ∃ y, localOut = some y ∧ ∀ w ∈ B, y ≠ out w

theorem decode_mass
    (j : Fin n) {ε τ E : ℝ} (ht : 0 < τ)
    (test : Weak (code F n d) line (Low d) τ E)
    (sep : (d : ℝ) ≤ τ^2 / 2 * Fintype.card F)
    (far : ((d+1 : ℕ) : ℝ) ≤ τ * Fintype.card F)
    (f : Vec F n → F) (read : (Vec F n → F) → Option W)
    (B : Finset W) (cover : ∀ g ∈ heavy (code F n d) f τ, ∀ w, read g = some w → w ∈ B)
    (out : W → Y) (localOut : Tape F n → Option Y)
    (a : Vec F n → F → Vec F n) (k : F → F)
    (ha : ∀ u i, Low D (fun t => a u t i)) (hk : Low D k)
    (r : S → F) (hr : Function.Injective r) (generic : ∀ s, k (r s) ≠ 0)
    (p : Tape F n → F → F → F) (rows : ∀ v s, Low d (p v (r s)))
    (col : ∀ v, Low (d*D) (fun t => p v t 0))
    (identity : ∀ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d →
      ∃ R : MvPolynomial (Fin n) F, R.totalDegree ≤ I ∧
        ∀ v : Tape F n, ∀ y, localOut v = some y →
          (∀ t, k t = 0 → word P (a v.1 t) = p v t 0) →
          MvPolynomial.eval v.1 R = 0 ∧
            (R = 0 → ∃ w, read (word P) = some w ∧ y = out w))
    (hrow : (d : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (hcol : ((d*D : ℕ) : ℝ) / Fintype.card S ≤ ε*τ^2/12)
    (hbad : (I : ℝ) / Fintype.card F ≤ ε*τ^2/12)
    (he : E ≤ ε/2 * Fintype.card (Seeds F n) * Fintype.card F) :
    mass (fun v => Misses out B (localOut v)) (patch (fun u s => a u (r s))
      (fun s => k (r s))) (fun v s => p v (r s)) f ≤
        ε * Fintype.card (Tape F n) * Fintype.card S * Fintype.card F := by
  classical
  refine patch_sound j ht test sep far f _ _ generic _ rows hr _ ?_
    hrow hcol (exceptional_rate hbad) he
  intro g hg
  obtain ⟨P,hP,rfl⟩ := mem_code.mp (mem_filter.mp hg).1
  obtain ⟨R,hdeg,agree⟩ := identity P hP
  let bad := univ.filter (fun x : Vec F n => R ≠ 0 ∧ MvPolynomial.eval x R = 0)
  refine ⟨bad ×ˢ (univ : Finset (Seeds F n)),?_,?_⟩
  · rw [card_product,card_univ]
    refine Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_)
    by_cases h : R = 0
    · simp [bad,h]
    · simpa only [bad,h,ne_eq,not_false_eq_true,true_and] using
        (zero_count h).trans (Nat.mul_le_mul_right (Fintype.card (Vec F n)) hdeg)
  · intro v active hv
    obtain ⟨y,hy,miss⟩ := active
    have ne : ¬ ∀ t, k t = 0 → word P (a v.1 t) = p v t 0 := by
      intro e
      obtain ⟨ev,ok⟩ := agree v y hy e
      by_cases h : R = 0
      · obtain ⟨w,hw,eq⟩ := ok h
        exact miss w (cover _ hg w hw) eq
      · exact hv (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h,ev⟩,mem_univ _⟩)
    push Not at ne
    obtain ⟨t,ht,hn⟩ := ne
    exact node_diff ha hk v r P hP (p v) (rows v) (col v) ht hn

end General.Compressed.LineTest
