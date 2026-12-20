import FirstCircuit
import NandShift

/-! The visible prefix reserves R blocks per slot. The final m bits
are a proposed outer view. All other suffix bits are free. -/
namespace General.Compressed.NandCode

def offset (s R w m : ℕ) := (s*R+m)*w - m

theorem offset_eq {s R w m : ℕ} (hw : 0 < w) :
    offset s R w m + m = (s*R+m)*w := by
  unfold offset
  have := Nat.le_mul_of_pos_right (s*R+m) hw
  omega

theorem visible_le {s R w m : ℕ} (hw : 0 < w) :
    s*R*w ≤ offset s R w m := by
  unfold offset
  rw [Nat.add_mul]
  have := Nat.le_mul_of_pos_right m hw
  omega

def firstPair (n R w m : ℕ) (port : ℕ → ℕ → ℕ) (z : ℕ) : Pos :=
  let j := z / min w m
  let a := z % min w m
  (j*R*w+a,n+port j a)

def firstCheck (c : NandCode) (s R w m : ℕ) (port : ℕ → ℕ → ℕ) : NandCode :=
  let n := offset s R w m
  enforce (shift n c) (firstPair n R w m port) (s * min w m)

variable {s R w m n : ℕ} {port : ℕ → ℕ → ℕ} {c : NandCode}

theorem first_size (c : NandCode) (s R w m : ℕ) (port : ℕ → ℕ → ℕ) :
    wires (firstCheck c s R w m port) =
      offset s R w m + wires c + 2 + 7 * (s * min w m) := by
  unfold firstCheck
  rw [enforce_size,shift_size]

theorem first_lt (hr : 0 < R) (hn : s*R*w ≤ n)
    {j a : ℕ} (hj : j < s) (ha : a < min w m) : j*R*w+a < n := by
  have h := StarGame.coord_lt _ _ _ _ hj hr
  rw [Nat.add_zero] at h
  exact (StarGame.coord_lt _ _ _ _ h (ha.trans_le (min_le_left _ _))).trans_le hn

theorem first_range (hr : 0 < R) (hn : s*R*w ≤ n)
    (bound : ∀ j < s, ∀ a < min w m, port j a < wires c) :
    InRange (wires (shift n c)) (firstPair n R w m port) (s * min w m) := by
  intro z hz
  have hp : 0 < min w m := Nat.pos_of_ne_zero (fun he => by simp [he] at hz)
  have hj := (Nat.div_lt_iff_lt_mul hp).mpr hz
  have ha := Nat.mod_lt z hp
  rw [shift_size]
  exact ⟨(first_lt hr hn hj ha).trans_le (Nat.le_add_right _ _),
    Nat.add_lt_add_left (bound _ hj _ ha) _⟩

theorem first_iff {p : Point} (wf : WF c) (hr : 0 < R) (hn : s*R*w ≤ n)
    (bound : ∀ j < s, ∀ a < min w m, port j a < wires c)
    (hp : p.length = n) (x : Cube (n+c.1)) (y : Cube c.1)
    (e : List.ofFn x = p ++ List.ofFn y) :
    output (enforce (shift n c) (firstPair n R w m port) (s * min w m)) x = true ↔
      output c y = true ∧ ∀ j < s, ∀ a < min w m,
        wire (List.ofFn x) (j*R*w+a) = wire (trace c y) (port j a) := by
  erw [enforce_trace (shift_wf n wf) (first_range hr hn bound) x]
  have right (u : ℕ) : wire (trace (shift n c) x) (n+u) = wire (trace c y) u := by
    rw [shift_trace p hp x y e]
    simpa only [hp] using wire_append p (trace c y) u
  have left (u : ℕ) (hu : u < n) :
      wire (trace (shift n c) x) u = wire (List.ofFn x) u :=
    getD_foldl_step (List.ofFn x) (shift n c).2.2 u (by rw [List.length_ofFn]; exact hu.trans_le (Nat.le_add_right _ _))
  have ho : output (shift n c) x = output c y := right c.2.1
  rw [ho]
  simp only [Bool.and_eq_true,List.all_eq_true,List.mem_range,beq_iff_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h j hj a ha
    have H := h _ (StarGame.coord_lt _ _ _ _ hj ha)
    obtain ⟨hd,hm⟩ := Decoder.div_mod_split (j := j) ha
    simp only [firstPair,hd,hm,left _ (first_lt hr hn hj ha),right] at H
    exact H
  · intro h z hz
    have hp' : 0 < min w m := Nat.pos_of_ne_zero (fun he => by simp [he] at hz)
    have hj := (Nat.div_lt_iff_lt_mul hp').mpr hz
    have ha := Nat.mod_lt z hp'
    simp only [firstPair,left _ (first_lt hr hn hj ha),right]
    exact h _ hj _ ha

end General.Compressed.NandCode
