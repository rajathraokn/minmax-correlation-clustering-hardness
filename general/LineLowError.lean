import LineTruncate
import LineNoise

/-! An elementary near-perfect point-line theorem. The loss is
polynomial in the degree, independent of dimension. -/
namespace General.Compressed.LineTest
open Finset
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

theorem low_error {f : Vec F n → F} {δ : ℝ} (hd : 0 ≤ δ)
    (room : d+2 ≤ Fintype.card F) (wide : n*(d+1) < Fintype.card F)
    (small : 4*((d : ℝ)+2)^3 * δ < 1) (close : CloseLines d f δ) :
    ∃ g ∈ code F n d, (1 - 3*((d : ℝ)+2)^2*δ) * Fintype.card (Vec F n) ≤ score f g := by
  let η := ((d : ℝ)+2)*δ
  let β := 2*((d : ℝ)+1)*η
  have large : d+1 ≤ (univ.erase (0 : F)).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨S,sub,card⟩ := exists_subset_card_eq large
  let e := (S.equivFinOfCardEq card).symm
  let r : Fin (d+1) ↪ F := ⟨fun i => (e i).val,fun _ _ h => e.injective (Subtype.ext h)⟩
  have hr (i) : r i ≠ 0 := ne_of_mem_erase (sub (e i).property)
  obtain ⟨g,rel⟩ := consensus r hr f (errors_le close r)
  have nonneg : 0 ≤ (d : ℝ)*δ := by positivity
  have sq : 0 ≤ (d : ℝ)^2*δ := by positivity
  have cube : 0 ≤ (d : ℝ)^3*δ := by positivity
  have slack : β + ((d : ℝ)+1)*(η+β) < 1 := by
    unfold β η
    linarith only [hd,nonneg,sq,cube,small]
  have ok := fun s => exact_identity hr rel s slack (errors_le close s)
  refine ⟨g,all_lines_code r g wide (interpolate_line r g ok),?_⟩
  refine le_trans ?_ (consensus_close (errors_le close r) rel)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [hd,nonneg,sq]

end General.Compressed.LineTest
