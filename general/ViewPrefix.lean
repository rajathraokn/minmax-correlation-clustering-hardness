import FirstPairs

namespace General.Compressed.NandCode

theorem ofFn_surj (L : List Bool) (k : ℕ) (h : L.length = k) :
    ∃ x : Fin k → Bool, List.ofFn x = L := by
  subst h
  exact ⟨L.get, List.ofFn_get L⟩



theorem glue_split (n m k : ℕ) (hk : k = n + m) (x : Fin k → Bool) :
    ∃ z : Fin m → Bool,
      ((List.ofFn x).take n).length = n ∧
      List.ofFn x = (List.ofFn x).take n ++ List.ofFn z := by
  obtain ⟨z, hz⟩ := ofFn_surj ((List.ofFn x).drop n) m
    (by simp only [List.length_drop, List.length_ofFn]; omega)
  refine ⟨z, by simp only [List.length_take, List.length_ofFn]; omega, ?_⟩
  rw [hz, List.take_append_drop]

variable {m : ℕ}

def copyBits (f : ℕ → Cube m) (R w n : ℕ) : Point :=
  List.ofFn fun i : Fin n => if h : i.val % w < m then
    f (i.val / w / R) ⟨i.val % w,h⟩ else false

theorem copy_read (f : ℕ → Cube m) {s R w n j r a : ℕ}
    (hn : s * R * w ≤ n) (hj : j < s) (hr : r < R) (ha : a < min w m)
    (ys : Point) :
    wire (copyBits f R w n ++ ys) ((j*R+r)*w+a) = f j ⟨a,(lt_min_iff.mp ha).2⟩ := by
  obtain ⟨hw,hm⟩ := lt_min_iff.mp ha
  have lt := (StarGame.coord_lt _ _ _ _ (StarGame.coord_lt _ _ _ _ hj hr) hw).trans_le hn
  have l : (j*R+r)*w+a < (copyBits f R w n).length := by simpa [copyBits] using lt
  rw [wire,List.getD_eq_getElem?_getD,List.getElem?_append_left l,
    ← List.getD_eq_getElem?_getD,copyBits,getD_ofFn_lt _ _ lt]
  obtain ⟨hd,hb⟩ := Decoder.div_mod_split (j := j*R+r) hw
  simp only [hd,hb,(Decoder.div_mod_split (j := j) hr).1,dite_eq_left hm]

theorem symbol_of_read {c : NandCode} (x : Solution c) {w u : ℕ} {a : Cube m}
    (short : Short w a)
    (h : ∀ b, ∀ hb : b < min w m,
      wire (List.ofFn x.val) (u*w+b) = a ⟨b,(lt_min_iff.mp hb).2⟩) :
    symbol w x u = a := by
  funext b
  by_cases hb : b.val < w
  · simp only [symbol,shortSlice,ite_eq_left hb]
    exact h _ (lt_min hb b.isLt)
  · simp [symbol,shortSlice,hb,short b (by omega)]

end General.Compressed.NandCode
