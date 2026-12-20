import NandOutput
import NandMachine
import VisibleBound

/-! Compare every meaningful bit of each repeated visible symbol to the
first copy. The auxiliary suffix and unused input bits are unrestricted. -/
namespace General.Compressed.NandCode

def pairAt (w R m i : ℕ) : Pos :=
  let d := i / min w m
  let b := i % min w m
  (d*w+b, d/R*R*w+b)

def repeatCheck (c : NandCode) (w R m slots : ℕ) :=
  enforce c (pairAt w R m) (slots * R * min w m)

theorem repeat_size (c : NandCode) (w R m slots : ℕ) :
    wires (repeatCheck c w R m slots) = wires c + 2 + 7*(slots * R * min w m) :=
  enforce_size _ _ _

variable {m w R k slots : ℕ} {c : NandCode}

theorem pair_in_range (h : c.1 = (slots * R + k) * w) :
    InRange c.1 (pairAt w R m) (slots * R * min w m) := by
  intro i hi
  have hp : 0 < min w m := Nat.pos_of_ne_zero (fun he => by simp [he] at hi)
  have hd : i / min w m < slots * R := (Nat.div_lt_iff_lt_mul hp).mpr hi
  have hb : i % min w m < w := (Nat.mod_lt i hp).trans_le (min_le_left _ _)
  have lt := StarGame.coord_lt _ _ _ _ (hd.trans_le (Nat.le_add_right _ k)) hb
  have le := Nat.mul_le_mul_right w (Nat.div_mul_le_self (i / min w m) R)
  rw [h]
  exact ⟨lt,lt_of_le_of_lt (Nat.add_le_add_right le _) lt⟩

theorem pair_at {q j a : ℕ} (hq : q < R) (ha : a < min w m) :
    pairAt w R m ((j*R+q)*min w m+a) = ((j*R+q)*w+a,j*R*w+a) := by
  obtain ⟨hd,hm⟩ := Decoder.div_mod_split (j := j*R+q) ha
  simp only [pairAt,hd,hm,(Decoder.div_mod_split (j := j) hq).1]

/-- At first only the first copy must determine an accepting view.
A complete encoding must admit consistent choices of all the copies. -/
structure FirstCopy (c : NandCode) (w R k : ℕ) (T : ViewTest m)
    (ok : ℕ → Point → Bool) (i : ℕ) : Prop where
  valid : WF c
  inputs : c.1 = (T.slots*R+k) * w
  forward : ∀ y : Decoder.ValidView m ok i, ∃ x : Solution c, ∀ j < T.slots, ∀ q < R,
    symbol w x (j*R+q) = T.answer i j y.val
  backward : ∀ x : Solution c, ∃ y : Decoder.ValidView m ok i, ∀ j < T.slots,
    symbol w x (j*R) = T.answer i j y.val

theorem repeat_accept (wf : WF c) (h : c.1 = (slots*R+k)*w) (x : Cube c.1) :
    output (repeatCheck c w R m slots) x = true ↔ output c x = true ∧
      ∀ i < slots * R * min w m, wire (List.ofFn x) (pairAt w R m i).1 =
        wire (List.ofFn x) (pairAt w R m i).2 := by
  have e := enforce_output wf (ps := pairAt w R m) (pair_in_range h) x
  change output (repeatCheck c w R m slots) x = _ at e
  rw [e]
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq]

theorem uniform_bits {x : Solution c} {u v : ℕ}
    (h : symbol (m := m) w x u = symbol w x v)
    {a : ℕ} (ha : a < min w m) :
    wire (List.ofFn x.val) (u*w+a) = wire (List.ofFn x.val) (v*w+a) := by
  obtain ⟨hw,hm⟩ := lt_min_iff.mp ha
  simpa only [symbol,shortSlice,ite_eq_left hw] using congrFun h ⟨a,hm⟩

theorem FirstCopy.certify {T : ViewTest m} {ok : ℕ → Point → Bool} {i : ℕ}
    (h : FirstCopy c w R k T ok i) :
    Witness (repeatCheck c w R m T.slots) w R k T ok i := by
  refine ⟨enforce_wf h.valid (pair_in_range h.inputs),h.inputs,?_,?_⟩
  · intro y
    obtain ⟨x,hx⟩ := h.forward y
    refine ⟨⟨x.val,(repeat_accept h.valid h.inputs x.val).mpr ⟨x.property,?_⟩⟩,hx⟩
    intro z hz
    have hp : 0 < min w m := Nat.pos_of_ne_zero (fun he => by simp [he] at hz)
    have hd := (Nat.div_lt_iff_lt_mul hp).mpr hz
    have hr : 0 < R := Nat.pos_of_ne_zero (fun he => by simp [he] at hd)
    have hj := (Nat.div_lt_iff_lt_mul hr).mpr hd
    have hq := Nat.mod_lt (z / min w m) hr
    have ha := Nat.mod_lt z hp
    have key := uniform_bits ((hx _ hj _ hq).trans (hx _ hj 0 hr).symm) ha
    have eq := pair_at (j := z / min w m / R) hq ha
    simp only [Nat.div_add_mod', Nat.add_zero] at eq key
    rw [eq]
    exact key
  · intro x
    obtain ⟨hx,he⟩ := (repeat_accept h.valid h.inputs x.val).mp x.property
    obtain ⟨y,hy⟩ := h.backward ⟨x.val,hx⟩
    refine ⟨y,fun j hj q hq => ?_⟩
    rw [← hy j hj]
    funext a
    by_cases hw : a.val < w
    · have ha := lt_min hw a.isLt
      have hh := he _ (StarGame.coord_lt _ _ _ _ (StarGame.coord_lt _ _ _ _ hj hq) ha)
      rw [pair_at hq ha] at hh
      simp only [symbol,shortSlice,ite_eq_left hw]
      exact hh
    · simp [symbol,shortSlice,hw]

end General.Compressed.NandCode
