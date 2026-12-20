import LinePencil

/-! Reindex geometric incidences by anchor and nonzero direction.
The identities use unnormalized finite sums throughout. -/
namespace General.Compressed.LineTest
open Finset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {n : ℕ}

omit [Fintype F] [DecidableEq F] in
theorem rebase {x : Vec F n} {p : Seeds F n} (hx : x ∈ support p) :
    support (x,p.2) = support p := by
  obtain ⟨z,rfl⟩ := hx
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨z+t,by simp [line,add_smul,add_assoc]⟩
  · rintro ⟨t,rfl⟩
    exact ⟨t-z,by simp [line,sub_smul,add_assoc]⟩

theorem direction_count (x v : Vec F n) (hv : v ≠ 0) :
    ((univ.erase (0 : Vec F n)).filter fun w => support (x,w) = support (x,v)).card =
      Fintype.card F - 1 := by
  let scale (t : Fˣ) := (t : F) • v
  have inj : Function.Injective scale := fun _ _ he => Units.ext (cancel_coeff hv he)
  rw [← Fintype.card_units,← card_univ,← card_image_of_injective _ inj]
  congr 1
  ext w
  simp only [mem_filter,mem_erase,mem_univ,and_true,mem_image,true_and]
  constructor
  · rintro ⟨hw,he⟩
    have mem : x+w ∈ support (x,v) := he ▸ (show x+w ∈ support (x,w) from ⟨1,by simp [line]⟩)
    obtain ⟨t,ht⟩ := mem
    have e : t • v = w := add_left_cancel ht
    have nz : t ≠ 0 := by intro h; rw [h,zero_smul] at e; exact hw e.symm
    exact ⟨Units.mk0 t nz,e⟩
  · rintro ⟨t,rfl⟩
    refine ⟨nonzero_direction t.ne_zero hv,?_⟩
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z*(t:F),by simp [line,scale,smul_smul]⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z*(t:F)⁻¹,by simp [line,scale,smul_smul]⟩

theorem sum_directions (H : Vec F n → Set (Vec F n) → ℝ) (x : Vec F n) :
    ∑ v ∈ univ.erase (0 : Vec F n), H x (support (x,v)) =
      ∑ L ∈ (lines F n).filter (fun L => x ∈ L), ((Fintype.card F - 1 : ℕ) : ℝ) * H x L := by
  have maps : ∀ v ∈ univ.erase (0 : Vec F n),
      support (x,v) ∈ (lines F n).filter (fun L => x ∈ L) := by
    intro v hv
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(x,v),mem_filter.mpr
      ⟨mem_univ _,ne_of_mem_erase hv⟩,rfl⟩,⟨0,by simp [line]⟩⟩
  rw [← sum_fiberwise_of_maps_to (g := fun v => support (x,v)) maps]
  refine sum_congr rfl fun L hL => ?_
  obtain ⟨hL,hx⟩ := mem_filter.mp hL
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hL
  rw [← rebase hx,← direction_count x p.2 (mem_filter.mp hp).2,← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun _ hv => congrArg (H x) (mem_filter.mp hv).2

theorem incidence (H : Vec F n → Set (Vec F n) → ℝ) :
    ∑ x, ∑ v ∈ univ.erase (0 : Vec F n), H x (support (x,v)) =
      ((Fintype.card F - 1 : ℕ) : ℝ) *
        ∑ L ∈ lines F n, ∑ x ∈ univ.filter (fun x => x ∈ L), H x L := by
  simp_rw [sum_directions H,sum_filter]
  rw [sum_comm]
  simp [mul_sum,mul_ite]

theorem sum_support {v : Seeds F n} (hv : v.2 ≠ 0) (f : Vec F n → ℝ) :
    ∑ x ∈ univ.filter (fun x => x ∈ support v), f x = ∑ z, f (line v z) := by
  have inj : Function.Injective (line v) :=
    fun _ _ h => cancel_coeff hv (add_left_cancel h)
  have he : univ.filter (fun x => x ∈ support v) = univ.image (line v) := by
    ext x
    simp [support]
  rw [he,sum_image inj.injOn]

theorem point_first (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (H : Vec F n → Set (Vec F n) → ℝ) :
    ∑ x, ∑ w ∈ univ.erase (0 : Vec F n), H x (support (x,w)) =
      ((Fintype.card F - 1 : ℕ) : ℝ) * ∑ L ∈ lines F n, ∑ z, H (line (v L) z) L := by
  rw [incidence]
  congr 1
  refine sum_congr rfl fun L hL => ?_
  have h := sum_support (mem_filter.mp (hv L hL).1).2 (fun x => H x L)
  rw [(hv L hL).2] at h
  exact h

theorem point_mass (v : Set (Vec F n) → Seeds F n)
    (hv : ∀ L ∈ lines F n, v L ∈ moving F n ∧ support (v L) = L)
    (H : Vec F n → Set (Vec F n) → ℝ) {a : ℝ}
    (h : a * (lines F n).card * Fintype.card F ≤
      ∑ L ∈ lines F n, ∑ z, H (line (v L) z) L) :
    a * Fintype.card (Vec F n) * (univ.erase (0 : Vec F n)).card ≤
      ∑ x, ∑ w ∈ univ.erase (0 : Vec F n), H x (support (x,w)) := by
  have one := point_first v hv (fun _ _ => 1)
  simp only [sum_const,nsmul_eq_mul,card_univ,mul_one] at one
  rw [point_first v hv H,mul_assoc,one]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card F-1))]

noncomputable def anchorScore (v : Set (Vec F n) → Seeds F n) (G : Set (Vec F n) → F → ℝ)
    (x : Vec F n) (L : Set (Vec F n)) : ℝ :=
  ∑ z, if line (v L) z = x then G L z else 0

theorem anchor_at (v : Set (Vec F n) → Seeds F n) (G : Set (Vec F n) → F → ℝ)
    {L : Set (Vec F n)} (hv : (v L).2 ≠ 0) (z : F) :
    anchorScore v G (line (v L) z) L = G L z := by
  have hinj : Function.Injective (line (v L)) := fun _ _ he =>
    cancel_coeff hv (add_left_cancel he)
  simp [anchorScore,hinj.eq_iff]

end General.Compressed.LineTest
