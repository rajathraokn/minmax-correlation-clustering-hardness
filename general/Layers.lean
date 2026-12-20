import CascadeTime

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {b m i : ℕ} {X : Type} {ι : X ↪ List Bool} {N M : X → ℕ}

def startLevel (b m : ℕ) := min m (Nat.log 2 (2 * cutoff b))

theorem start_small (b m : ℕ) : 2^startLevel b m ≤ 2 * cutoff b :=
  Nat.pow_le_of_le_log (by unfold cutoff; positivity) (min_le_right _ _)

theorem start_big (h : startLevel b m ≤ i) (hi : i < m) : cutoff b < 2^i := by
  by_contra! hle
  have up : i+1 ≤ Nat.log 2 (2 * cutoff b) :=
    Nat.le_log_of_pow_le (by decide) (by rw [pow_succ,Nat.mul_comm]; omega)
  unfold startLevel at h
  omega

theorem start_poly : ComputableInPolyTime (fun p : ℕ × ℕ => startLevel p.1 p.2)
    (encProd encUnary encUnary) encUnary := by
  have t := unary_add' (fst encUnary encUnary) (const 1)
  have sq := unary_mul' t t
  have four := unary_mul' sq sq
  simp only [startLevel,cutoff,show ∀ x : ℕ, x^4 = x*x*(x*x) by intro x; ring]
  exact unary_min.comp ((snd _ _).prod (unary_log_two.comp (unary_mul' (const 2)
    (unary_mul' (const 2) four))))

theorem start_time (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) :
    CascadeTime ι N (fun x => startLevel (scale (N x)) (M x)) :=
  direct_time size (start_poly.comp ((unary_scale.comp size).prod dim)) pos
    (fun x => (min_le_left _ _).trans (bound x)) (fun _ => start_small _ _)

/-- Data for a single step from i bits to i+1 bits. Each entry consists
of all shifts, candidate centers, and all ordered lists of b+1 shifts. -/
abbrev Layer := Bits × List Bits × List Bits
abbrev encLayer := encProd encBits (encProd (encList encBits) (encList encBits))

def layer (b i : ℕ) : Layer :=
  let points := tuples [false,true] i
  (points,slotRows (i+1) b,tuples points (b+1))

private theorem layer_bound {N i : ℕ} (pos : 2 ≤ N) (hi : i+1 ≤ scale N) :
    (2^(i+1)+1)^scale N * (2^i)^(scale N+1) ≤ N^(4*8) := by
  apply le_trans _ ((budget_le (scale_pos pos) hi).trans (scale_poly pos 8))
  rw [budget]
  omega

theorem layer_poly (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x + 1 ≤ scale (N x)) :
    ComputableInPolyTime (fun x => layer (scale (N x)) (M x)) ι encLayer := by
  have hn : PolyBounded (fun x => (ι x).length) N := by simpa using size.polyBounded_length
  have cap := hn.pow (4*8)
  have width := unary_scale.comp size
  have pts := cube_poly dim size pos (fun x => (Nat.le_succ _).trans (bound x))
  refine pts.prod ((slotRows_poly (unary_add' dim (const 1)) size pos bound width
    (cap.mono ?_)).prod (tuples_poly pts (unary_add' width (const 1)) (cap.mono ?_)))
  · intro x
    exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (layer_bound (pos x) (bound x))
  · intro x
    rw [tuples_length]
    change (max 1 (2 ^ M x)) ^ (scale (N x)+1) ≤ _
    rw [Nat.max_eq_right (Nat.one_le_pow _ _ (by decide) : 1 ≤ 2 ^ M x)]
    exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (layer_bound (pos x) (bound x))

def layers (b m : ℕ) := ((List.range m).drop (startLevel b m)).map (layer b)

theorem layers_poly (size : ComputableInPolyTime N ι encUnary)
    (dim : ComputableInPolyTime M ι encUnary) (pos : ∀ x, 2 ≤ N x)
    (bound : ∀ x, M x ≤ scale (N x)) :
    ComputableInPolyTime (fun x => layers (scale (N x)) (M x)) ι (encList encLayer) := by
  let L (x : X) := (List.range (M x)).drop (startLevel (scale (N x)) (M x))
  have hl := listDropWithInput (unary_range' dim)
    (start_poly.comp ((unary_scale.comp size).prod dim))
  have step := unary_min.comp ((snd ι encUnary).prod
    (unary_sub.comp ((dim.comp (fst ι encUnary)).prod (const 1))))
  have h := layer_poly (size.comp (fst ι encUnary)) step (fun p => pos p.1) (by
    intro p
    have := scale_pos (pos p.1)
    have := bound p.1
    change min p.2 (M p.1 - 1) + 1 ≤ scale (N p.1)
    omega)
  have eq (x : X) : layers (scale (N x)) (M x) =
      (L x).map (fun i => layer (scale (N x)) (min i (M x - 1))) := by
    apply List.map_congr_left
    intro i hi
    have lt := List.mem_range.mp (List.mem_of_mem_drop hi)
    rw [Nat.min_eq_left (by omega)]
  simp_rw [eq]
  exact mapWithInput hl h

end General.Compressed
