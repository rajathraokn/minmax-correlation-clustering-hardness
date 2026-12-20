import Decoder

namespace General.Compressed
/-- Elementary bound for a nonuniform finite sampler: if every fiber of `f`
has size at most `k / |β| + 1`, then the empirical sum of any `[0,1]`-valued
payoff is at most `k` times its average plus `|β|`. -/
theorem sampler_bound {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] (k : ℕ)
    (f : Fin k → β)
    (hf : ∀ y : β, (Finset.univ.filter (fun i => f i = y)).card ≤ k / Fintype.card β + 1)
    (b : β → ℝ) (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    ∑ i, b (f i) ≤ (k : ℝ) * ((∑ y, b y) / (Fintype.card β : ℝ)) + (Fintype.card β : ℝ) := by
  have hnpos : (0 : ℝ) < (Fintype.card β : ℝ) := by
    exact_mod_cast Fintype.card_pos
  -- Step 1: regroup the sum by fibers.
  have h1 : ∑ i, b (f i)
      = ∑ y, ((Finset.univ.filter (fun i => f i = y)).card : ℝ) * b y := by
    rw [← Finset.sum_fiberwise Finset.univ f (fun i => b (f i))]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hc : ∀ i ∈ Finset.univ.filter (fun i => f i = y), b (f i) = b y := by
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  -- Step 2: use the fiber bound.
  have h2 : ∑ y, ((Finset.univ.filter (fun i => f i = y)).card : ℝ) * b y
      ≤ ∑ y, (((k / Fintype.card β : ℕ) : ℝ) + 1) * b y := by
    apply Finset.sum_le_sum
    intro y _
    refine mul_le_mul_of_nonneg_right ?_ (hb0 y)
    have := hf y
    exact_mod_cast this
  -- Step 3: split the sum.
  have h3 : ∑ y, (((k / Fintype.card β : ℕ) : ℝ) + 1) * b y
      = ((k / Fintype.card β : ℕ) : ℝ) * ∑ y, b y + ∑ y, b y := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    ring
  -- Step 4: natural division is below real division.
  have hq : ((k / Fintype.card β : ℕ) : ℝ) ≤ (k : ℝ) / (Fintype.card β : ℝ) := by
    rw [le_div_iff₀ hnpos]
    exact_mod_cast Nat.div_mul_le_self k (Fintype.card β)
  -- Step 5: bounds on the total payoff.
  have hs0 : 0 ≤ ∑ y, b y := Finset.sum_nonneg (fun y _ => hb0 y)
  have hs1 : ∑ y, b y ≤ (Fintype.card β : ℝ) := by
    have hle : ∑ y, b y ≤ ∑ _y : β, (1 : ℝ) := Finset.sum_le_sum (fun y _ => hb1 y)
    simpa using hle
  have h4 : ((k / Fintype.card β : ℕ) : ℝ) * ∑ y, b y
      ≤ (k : ℝ) / (Fintype.card β : ℝ) * ∑ y, b y :=
    mul_le_mul_of_nonneg_right hq hs0
  have h5 : (k : ℝ) / (Fintype.card β : ℝ) * ∑ y, b y
      = (k : ℝ) * ((∑ y, b y) / (Fintype.card β : ℝ)) := by
    ring
  rw [h1]
  refine h2.trans ?_
  rw [h3, ← h5]
  exact add_le_add h4 hs1

/-- The modular sampler `i ↦ i mod n`. -/
def modSampler (n k : ℕ) (hn : 0 < n) : Fin k → Fin n :=
  fun i => ⟨i.val % n, Nat.mod_lt _ hn⟩

/-- Fiber bound for the modular sampler, via an injective map into `range (k / n + 1)`. -/
theorem modSampler_fiber (n k : ℕ) (hn : 0 < n) (y : Fin n) :
    (Finset.univ.filter (fun i => modSampler n k hn i = y)).card
      ≤ k / Fintype.card (Fin n) + 1 := by
  rw [Fintype.card_fin]
  have key : (Finset.univ.filter (fun i => modSampler n k hn i = y)).card
      ≤ (Finset.range (k / n + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun i : Fin k => i.val / n)
    · intro a _
      apply Finset.mem_range.mpr
      show a.val / n < k / n + 1
      have hle : a.val / n ≤ k / n := by
        exact Nat.div_le_div_right a.isLt.le
      exact Nat.lt_succ_of_le hle
    · intro a ha c hc hac
      have ha' : modSampler n k hn a = y := by simpa using ha
      have hc' : modSampler n k hn c = y := by simpa using hc
      have hac' : a.val / n = c.val / n := hac
      have hma : a.val % n = y.val := congrArg Fin.val ha'
      have hmc : c.val % n = y.val := congrArg Fin.val hc'
      apply Fin.ext
      calc a.val = n * (a.val / n) + a.val % n := (Nat.div_add_mod _ _).symm
        _ = n * (c.val / n) + c.val % n := by rw [hac', hma, hmc]
        _ = c.val := Nat.div_add_mod _ _
  rw [Finset.card_range] at key
  exact key

/-- The sampling bound specialised to the modular sampler on `Fin n`. -/
theorem modSampler_bound (n k : ℕ) (hn : 0 < n) (b : Fin n → ℝ)
    (hb0 : ∀ y, 0 ≤ b y) (hb1 : ∀ y, b y ≤ 1) :
    ∑ i, b (modSampler n k hn i) ≤ (k : ℝ) * ((∑ y, b y) / (n : ℝ)) + (n : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := sampler_bound k (modSampler n k hn) (modSampler_fiber n k hn) b hb0 hb1
  rw [Fintype.card_fin] at h
  exact h

end General.Compressed
