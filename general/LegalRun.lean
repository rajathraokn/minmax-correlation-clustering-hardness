import SlotsRun

namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

variable {m b : ℕ}

def patternOf (t : Probe (Cube m) b) : Pattern :=
  (wordKey t.1,List.ofFn fun i => wordKey (t.2 i))

def additions (x y : Bits) : Bits := y.filter fun a => !(x.contains a)

def testAdditions (p : Pattern) : Bool :=
  decide ((p.2.map (additions p.1)).flatten.Nodup)

theorem testAdditions_poly : ComputableInPolyTime testAdditions encPattern encBool := by
  let V := encProd encPattern encBits
  have x := (fst V encPoint).fst'.fst'
  have one : ComputableInPolyTime (fun z : Pattern × Bits => additions z.1.1 z.2)
      V encBits := filterWithInput (snd encPattern encBits)
    (bool_not.comp (contains x (snd V encPoint)))
  exact decide_nodup ((flatten encPoint).comp
    (mapWithInput (f := fun z => additions z.1) (snd encBits (encList encBits)) one))

theorem mem_additions {u : Point} {X Y : Word m} :
    u ∈ additions (wordKey X) (wordKey Y) ↔ ∃ a ∈ Y, a ∉ X ∧ List.ofFn a = u := by
  have mem (W : Word m) (p : Point) :
      p ∈ wordKey W ↔ ∃ a ∈ W, List.ofFn a = p := by simp [wordKey,bits]
  simp only [additions,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,mem]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,h⟩
    exact ⟨a,ha,fun hx => h ⟨a,hx,rfl⟩,rfl⟩
  · rintro ⟨a,ha,hx,rfl⟩
    refine ⟨⟨a,ha,rfl⟩,?_⟩
    rintro ⟨c,hc,eq⟩
    exact hx (List.ofFn_injective eq ▸ hc)

theorem testAdditions_iff (t : Probe (Cube m) b) (inc : ∀ i, t.1 ⊆ t.2 i) :
    testAdditions (patternOf t) = true ↔ Legal t := by
  rw [testAdditions,decide_eq_true_iff]
  simp only [patternOf,List.map_ofFn,Function.comp_def,
    List.nodup_flatten,List.pairwise_ofFn]
  constructor
  · rintro ⟨_,h⟩ i j ij x hx
    have xi := inc i (x := x)
    have xj := inc j (x := x)
    refine ⟨fun hj => ?_,xj⟩
    by_contra miss
    have hi : x ∈ t.2 i := by tauto
    have a := mem_additions.mpr ⟨x,hi,miss,rfl⟩
    have c := mem_additions.mpr ⟨x,hj,miss,rfl⟩
    rcases lt_or_gt_of_ne ij with l|l
    · exact List.disjoint_left.mp (h l) a c
    · exact List.disjoint_left.mp (h l) c a
  · intro legal
    constructor
    · intro l hl
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      exact List.Nodup.filter _ (ordered_nd.map List.ofFn_injective)
    · intro i j lt
      apply List.disjoint_left.mpr
      intro u hi hj
      obtain ⟨x,hx,miss,rfl⟩ := mem_additions.mp hi
      obtain ⟨y,hy,_,eq⟩ := mem_additions.mp hj
      have neq : ¬ (x ∈ t.2 i ↔ x ∈ t.1) := fun h => miss (h.mp hx)
      exact miss ((legal i j lt.ne x neq).mp (List.ofFn_injective eq ▸ hy))

end General.Compressed
