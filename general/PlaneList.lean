import ScalarRows

/-! A function on the domain of a plane is tested on all lines in
that domain, even if some collapse in the image. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

def BiLow (d : ℕ) (g : F × F → F) := ∀ a b : F × F, Low d (fun z : F => g (a+z • b))

omit [Fintype F] [DecidableEq F] in
theorem BiLow.row {g : F × F → F} (h : BiLow d g) (u : F) :
    Low d (fun s => g (s,u)) := by simpa using h (0,u) (1,0)

omit [Fintype F] [DecidableEq F] in
theorem BiLow.col {g : F × F → F} (h : BiLow d g) (s : F) :
    Low d (fun u => g (s,u)) := by simpa using h (s,0) (0,1)

theorem bi_separation {g h : F × F → F} (hg : BiLow d g) (hh : BiLow d h) (ne : g ≠ h) :
    score g h ≤ (Fintype.card F : ℝ)*d + (d : ℝ)*Fintype.card F := by
  obtain ⟨⟨s,u⟩,hne⟩ := Function.ne_iff.mp ne
  have grid := diff_of_node id (fun x z => g (x,z)) (fun x z => h (x,z))
    (fun x => ⟨hg.col x,hh.col x⟩) (t := s) (z := u) hne (hg.row u) (hh.row u)
  rw [score,Fintype.sum_prod_type]
  exact grid_bound Function.injective_id grid

noncomputable def explanations (d : ℕ) (t : ℝ) (f : F × F → F) :=
  heavy (univ.filter (BiLow d)) f (t+t/2)

theorem explanation_count (f : F × F → F) {t : ℝ} (ht : 0 < t)
    (rate : 4*(d : ℝ) ≤ t^2 * Fintype.card F) :
    ((explanations d t f).card : ℝ) * t^2 ≤ 2 := by
  let C := univ.filter (BiLow d : (F × F → F) → Prop)
  have size := heavy_bound C f (τ := t+t/2) (by positivity) (by
    intro g hg h hh ne
    refine (bi_separation (mem_filter.mp hg).2 (mem_filter.mp hh).2 ne).trans ?_
    rw [Fintype.card_prod,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_right rate
      (show 0 ≤ (Fintype.card F : ℝ) by positivity),
      show 0 ≤ t^2*(Fintype.card F : ℝ)^2 by positivity])
  exact le_trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht.le (show t ≤ t+t/2 by linarith) 2) (Nat.cast_nonneg _)) size

end General.Compressed.LineTest
