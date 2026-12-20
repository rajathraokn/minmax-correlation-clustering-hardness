import LineCorrect
import LinePencil
import LineAgreement

/-! Quantitative agreement between the original word and a correction.
This uses no global low-degree theorem. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n d : ℕ}
    (f : Vec F n → F) (v : Set (Vec F n) → Seeds F n) (p : Set (Vec F n) → F → F)
    {t ε : ℝ}

noncomputable def kept (d : ℕ) (t ε : ℝ) (L : Set (Vec F n)) :=
  trim (fun z => hit (f (line (v L) z)) (p L z))
    (conflicts (candidates d t (f ∘ line (v L)))) (ε * Fintype.card F)

noncomputable def anchors (d : ℕ) (t ε : ℝ) :=
  let D := univ.erase (0 : Vec F n)
  univ.filter fun x => 2*ε*D.card ≤
    ∑ w ∈ D, anchorScore v (kept f v p d t ε) x (support (x,w))

theorem anchors_large
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (ht : 0 < t) (he : 0 ≤ ε) (le : ε ≤ 1)
    (rate : 2*(d : ℝ) ≤ ε * Fintype.card F * t^2)
    (mass : 5*ε*(lines F n).card*Fintype.card F ≤
      ∑ L ∈ lines F n, ∑ z, hit (f (line (v L) z)) (p L z))
    (ne : (univ.erase (0 : Vec F n)).Nonempty) :
    ε * Fintype.card (Vec F n) ≤ ((anchors f v p d t ε).card : ℝ) :=
  dense_anchors v hv (fun L z => hit (f (line (v L) z)) (p L z))
    (by intros; unfold hit; split <;> norm_num)
    (fun L => conflicts (candidates d t (f ∘ line (v L))))
    he (fun _ _ => few_conflicts _ ht le rate) mass ne

theorem kept_agree
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (hp : ∀ L ∈ lines F n, Low d (p L)) (ht : t ≤ ε)
    (x w : Vec F n) (hw : w ≠ 0) :
    anchorScore v (kept f v p d t ε) x (support (x,w)) * (ε * Fintype.card F) ≤
      ∑ z, hit (f (line (x,w) z)) (correct d t f v x (line (x,w) z)) := by
  let L := support (x,w)
  have hL : L ∈ lines F n := mem_image.mpr
    ⟨(x,w),mem_filter.mpr ⟨mem_univ _,hw⟩,rfl⟩
  have hn := (mem_filter.mp (hv L hL).1).2
  have eq := (hv L hL).2
  let g := fun y => hit (f y) (correct d t f v x y)
  have mem : x ∈ support (v L) := by rw [eq]; exact ⟨0,by simp [line]⟩
  obtain ⟨r,hr⟩ := mem
  have hx : anchorScore v (kept f v p d t ε) x L = kept f v p d t ε L r :=
    (congrArg (fun y => anchorScore v (kept f v p d t ε) y L) hr.symm).trans
      (anchor_at v _ hn r)
  change anchorScore v _ x L * _ ≤ ∑ z, g (line (x,w) z)
  have e : (∑ z, g (line (x,w) z)) = ∑ z, g (line (v L) z) := by
    rw [← sum_support (v := (x,w)) hw,← sum_support hn,eq]
  rw [hx,e,kept,trim]
  have zero : 0 ≤ ∑ z, g (line (v L) z) := sum_nonneg fun _ _ => hit_nonneg _ _
  split
  · rwa [zero_mul]
  next h =>
    obtain ⟨b,uniq⟩ := not_or.mp h
    have good := not_lt.mp b
    by_cases hmatch : f (line (v L) r) = p L r
    · have ha : p L ∈ candidates d t (f ∘ line (v L)) := mem_filter.mpr
        ⟨mem_univ _,hp L hL,(mul_le_mul_of_nonneg_right ht (by positivity)).trans good⟩
      have pred (z : F) : correct d t f v x (line (v L) z) = p L z := by
        simpa only [hr] using correct_at t f v hn eq r ha hmatch uniq z
      rw [show hit (f (line (v L) r)) (p L r) = 1 by simp [hit,hmatch],one_mul]
      simpa only [g,pred] using good
    · simpa only [hit,ite_eq_right hmatch,zero_mul] using zero

theorem anchor_agreement
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (hp : ∀ L ∈ lines F n, Low d (p L)) (ht : t ≤ ε)
    (he : 0 ≤ ε) (small : 2*ε^2 ≤ 1)
    {x : Vec F n} (hx : x ∈ anchors f v p d t ε) :
    (2*ε^2 - 1 / Fintype.card F) * Fintype.card (Vec F n) ≤
      score f (correct d t f v x) := by
  refine pencil_transfer x (fun y => hit (f y) (correct d t f v x y))
    (by simp [correct,hit]) (fun _ => hit_nonneg _ _) small ?_
  have h := mul_le_mul_of_nonneg_right (mem_filter.mp hx).2
    (show 0 ≤ ε * Fintype.card F by positivity)
  rw [sum_mul] at h
  have b := h.trans (sum_le_sum fun w hw => kept_agree f v p hv hp ht x w (ne_of_mem_erase hw))
  rw [card_erase_of_mem (mem_univ _),card_univ,
    Nat.cast_sub (Fintype.card_pos : 1 ≤ Fintype.card (Vec F n)),Nat.cast_one] at b
  convert b using 1
  ring

end General.Compressed.LineTest
