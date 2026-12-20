import LineSampler

/-! Locally good directions at an anchor of a random plane. The
direction b+tc is the image of (1,t). Zero images count as failures. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}

noncomputable def directionWeight (v : Set (Vec F n) → Seeds F n)
    (G : Set (Vec F n) → F → ℝ) (x w : Vec F n) :=
  if w = 0 then 0 else anchorScore v G x (support (x,w))

theorem direction_bounds (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (f : Vec F n → F) (p : Set (Vec F n) → F → F) (d : ℕ) (t ε : ℝ)
    (x w : Vec F n) :
    0 ≤ directionWeight v (kept f v p d t ε) x w ∧
      directionWeight v (kept f v p d t ε) x w ≤ 1 := by
  unfold directionWeight
  split
  · simp
  next hw =>
    let L := support (x,w)
    have hL : L ∈ lines F n := mem_image.mpr
      ⟨(x,w),mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
    have mem : x ∈ support (v L) := by rw [(hv L hL).2]; exact ⟨0,by simp [line]⟩
    obtain ⟨z,hz⟩ := mem
    let G := kept f v p d t ε
    have b : anchorScore v G x L = G L z :=
      (congrArg (fun y => anchorScore v G y L) hz.symm).trans
        (anchor_at v _ (mem_filter.mp (hv L hL).1).2 z)
    change 0 ≤ anchorScore v G x L ∧ anchorScore v G x L ≤ 1
    rw [b]
    unfold G kept trim hit
    split_ifs <;> norm_num
    split <;> norm_num

noncomputable def poor (W : Vec F n → Vec F n → ℝ) (ε : ℝ) (x : Vec F n) :=
  univ.filter fun p : Seeds F n => (∑ z : F, W x (p.1 + z • p.2)) < ε * Fintype.card F

theorem few_poor (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (f : Vec F n → F) (p : Set (Vec F n) → F → F) {t ε : ℝ} (he : 0 ≤ ε)
    (large : 4 ≤ Fintype.card (Vec F n))
    (x : Vec F n) (hx : x ∈ anchors f v p d t ε) :
    ((poor (directionWeight v (kept f v p d t ε)) ε x).card : ℝ) *
      (ε/2 * Fintype.card F)^2 ≤ Fintype.card F * (Fintype.card (Vec F n) : ℝ)^2 := by
  let G := kept f v p d t ε
  have b := direction_bounds v hv f p d t ε x
  refine sampler (F := F) (directionWeight v G x) (fun w => (b w).1) (fun w => (b w).2)
    (t := ε) (r := ε/2) (by positivity) ?_
  have h := (mem_filter.mp hx).2
  rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub (by omega : 1 ≤ Fintype.card (Vec F n)),
    Nat.cast_one] at h
  rw [← add_sum_erase _ _ (mem_univ (0 : Vec F n)),show directionWeight v G x 0 = 0 by
    simp [directionWeight],zero_add]
  refine le_trans ?_ (h.trans_eq (sum_congr rfl fun w hw => ?_))
  · have l : (4 : ℝ) ≤ Fintype.card (Vec F n) := by exact_mod_cast large
    linarith only [mul_le_mul_of_nonneg_left l he]
  · exact (ite_eq_right (ne_of_mem_erase hw)).symm

omit [DecidableEq F] in
theorem plane_center (a : F × F) (R : Vec F n → Seeds F n → ℝ) :
    (∑ w : Plane F n, R (onPlane w a) w.2) = ∑ x, ∑ u, R x u := by
  simp only [Plane,Fintype.sum_prod_type,onPlane,rowBase,add_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun c _ => Equiv.sum_comp (Equiv.addRight (a.2 • c + a.1 • b))
    (fun x => R x (b,c))

end General.Compressed.LineTest
