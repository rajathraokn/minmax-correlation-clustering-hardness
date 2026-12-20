import NandDot

/-! One output of a state transition. The q old state bits are
one-hot, but the q raw input bits are unrestricted. -/
namespace General.Compressed.NandCode

def columnCost (q : ℕ) := (3+3*q)*q + (3+3*q)

def column (n q base : ℕ) (s : ℕ → ℕ) (f : ℕ → ℕ → Bool) :=
  bank n q (fun _ => base) f q ++
    dot (n+(3+3*q)*q) (fun i => (s i,portAt n q i)) q

variable {n q base : ℕ} {s : ℕ → ℕ} {f : ℕ → ℕ → Bool}

theorem column_length : (column n q base s f).length = columnCost q := by
  rw [column,List.length_append,bank_length,dot_length,columnCost]

theorem column_wf (hn : 0 < n) (hb : base+q ≤ n) (hs : ∀ i < q, s i < n) :
    gatesWF n (column n q base s f) := by
  rw [column,gatesWF_append,bank_length]
  exact ⟨bank_wf hn (fun _ _ => hb),dot_wf (by omega)
    (fun i hi => ⟨(hs i hi).trans_le (Nat.le_add_right _ _),port_lt hi⟩)⟩

theorem column_wire (xs : Point) (hn : 0 < xs.length) (hb : base+q ≤ xs.length)
    (hs : ∀ i < q, s i < xs.length) {a : ℕ} (ha : a < q)
    (hot : ∀ i < q, wire xs (s i) = true ↔ i = a) :
    wire ((column xs.length q base s f).foldl step xs) (xs.length+columnCost q-1) =
      f a ((reads xs base q).idxOf true) := by
  let ys := (bank xs.length q (fun _ => base) f q).foldl step xs
  have hl : ys.length = xs.length + (3+3*q)*q := by rw [length_foldl_step,bank_length]
  have ok := dot_wire ys (k := q) (p := fun i => (s i,portAt xs.length q i))
    (by omega) (fun i hi => by
      rw [hl]
      exact ⟨(hs i hi).trans_le (Nat.le_add_right _ _),port_lt hi⟩)
  have old (i) (hi : i < q) : wire ys (s i) = true ↔ i = a := by
    rw [show wire ys (s i) = wire xs (s i) from getD_foldl_step _ _ _ (hs i hi)]
    exact hot i hi
  have newbit : wire ys (portAt xs.length q a) = f a ((reads xs base q).idxOf true) :=
    bank_wire (base := fun _ => base) (f := f) xs hn (fun _ _ => hb) ha
  rw [hl,Nat.add_assoc] at ok
  rw [column,List.foldl_append,columnCost]
  apply Bool.eq_iff_iff.mpr
  rw [ok,← newbit]
  constructor
  · rintro ⟨i,hi,e,h⟩
    obtain rfl := (old i hi).mp e
    exact h
  · exact fun h => ⟨a,ha,(old a ha).mpr rfl,h⟩

end General.Compressed.NandCode
