import StarInner

namespace General.Compressed.StarGame

/-- Pack `d` vectors of length `k` into an `n`-bit vector; zero above `d*k`. -/
def pack (n d k : ℕ) (v : Fin d → Fin k → Bool) (i : Fin n) : Bool :=
  if h : i.val < d * k then
    v ⟨i.val / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)⟩
      ⟨i.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk => by simp [hk] at h)⟩
  else false

theorem pack_pad {n d k : ℕ} (v : Fin d → Fin k → Bool) (i : Fin n)
    (h : d * k ≤ i.val) : pack n d k v i = false := by
  have h' : ¬ (i.val < d * k) := by omega
  rw [pack, dite_eq_right h']

theorem pack_extract (n d k : ℕ) (hn : d * k ≤ n) (v : Fin d → Fin k → Bool)
    (s : Fin d) (j : Fin k) :
    (List.ofFn (pack n d k v)).getD (s.val * k + j.val) false = v s j := by
  have hj := j.isLt
  have hk : 0 < k := by omega
  have h1 : (s.val + 1) * k ≤ d * k := Nat.mul_le_mul (Nat.succ_le_of_lt s.isLt) le_rfl
  rw [add_mul, one_mul] at h1
  have hlt : s.val * k + j.val < d * k := by omega
  have e1 : (s.val * k + j.val) / k = s.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hj, zero_add]
  have e2 : (s.val * k + j.val) % k = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  rw [getD_ofFn_lt _ _ (lt_of_lt_of_le hlt hn), pack]
  split
  · exact congrArg₂ v (Fin.ext e1) (Fin.ext e2)
  next h => exact absurd hlt h


variable {m n : ℕ} (G : StarGame m)

theorem part_pack (fit : G.reads * G.bits ≤ n) (l : Fin G.reads → Cube G.bits)
    (s : Fin G.reads) :
    G.part (List.ofFn (pack n G.reads G.bits l)) s.val = l s := by
  funext j
  simp only [part, shortSlice, ite_eq_left j.isLt]
  exact pack_extract _ _ _ fit l s j

end General.Compressed.StarGame
