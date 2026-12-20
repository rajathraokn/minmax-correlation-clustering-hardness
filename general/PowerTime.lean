import PowerWire

/-! Polynomial-time evaluation of the powered rotation map. The walk state
is capped by `walkStep`, so it stays below `n + v` and the port list grows by
one entry per consumed base port. -/
namespace General.Compressed

open Turing.MultiTapeTM ComputableInPolyTime

abbrev encWalk := encProd encUnary (encList encUnary)

variable {X : Type} {ι : X ↪ List Bool} {k : ℕ} {step : Step} {t : X → ℕ}

private theorem unary_min {α : Type} {enc : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => min (a x) (b x)) enc encUnary :=
  (ComputableInPolyTime.ite (unary_le' ha hb) ha hb).of_enc_eq fun x => by
    by_cases h : a x ≤ b x <;> simp [h, Nat.min_def]

theorem words_poly (hk : 0 < k) (ht : ComputableInPolyTime t ι encUnary)
    (budget : PolyBounded (fun x => (ι x).length) (fun x => k^(t x))) :
    ComputableInPolyTime (fun x => portWords k (t x)) ι (encList (encList encUnary)) :=
  tuples_poly (const (List.range k)) ht (budget.mono fun x => by
    show max 1 (List.range k).length ^ t x ≤ k ^ t x
    rw [List.length_range, max_eq_right (show 1 ≤ k from hk)])

theorem degree_poly (hk : 0 < k) (ht : ComputableInPolyTime t ι encUnary)
    (budget : PolyBounded (fun x => (ι x).length) (fun x => k^(t x))) :
    ComputableInPolyTime (fun x => k^(t x)) ι encUnary :=
  (length_list' (words_poly hk ht budget)).of_enc_eq fun x => by
    simp only [portWords, tuples_length, List.length_range]

private theorem walkStep_poly (hs : ComputableInPolyTime step encStep encPos) :
    ComputableInPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => walkStep k step p.1.1 p.1.2 p.2)
      (encProd (encProd encUnary encWalk) encUnary) encWalk := by
  let E := encProd (encProd encUnary encWalk) encUnary
  have p : ComputableInPolyTime (fun p => p) E E := id'
  have n : ComputableInPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => p.1.1) E encUnary :=
    p.fst'.fst'
  have v : ComputableInPolyTime (fun p : (ℕ × (ℕ × List ℕ)) × ℕ => step (p.1.1,p.1.2.1,p.2))
      E encPos := hs.comp (n.prod (p.fst'.snd'.fst'.prod p.snd'))
  exact (unary_min n v.fst').prod (cons' (unary_min (const k) v.snd') p.fst'.snd'.snd')

private theorem getD_length (k r i : ℕ) : ((portWords k r).getD i []).length ≤ r := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (portWords k r)[i]? with
  | none => simp
  | some w =>
    simp only [Option.getD_some]
    exact ((tuples_mem _ _ _).mp (List.mem_of_getElem? h)).1.le

theorem powered_poly (hk : 0 < k) (hs : ComputableInPolyTime step encStep encPos)
    (ht : ComputableInPolyTime t ι encUnary)
    (budget : PolyBounded (fun x => (ι x).length) (fun x => k^(t x))) :
    ComputableInPolyTime (fun z : X × (ℕ × ℕ × ℕ) => powered k step (t z.1) z.2)
      (encProd ι encStep) encPos := by
  let E := encProd ι encStep
  have z : ComputableInPolyTime (fun z => z) E E := id'
  have words : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => portWords k (t z.1)) E
      (encList (encList encUnary)) := (words_poly hk ht budget).comp z.fst'
  have n : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => z.2.1) E encUnary := z.snd'.fst'
  have v : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => z.2.2.1) E encUnary :=
    z.snd'.snd'.fst'
  have i : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => z.2.2.2) E encUnary :=
    z.snd'.snd'.snd'
  have ds : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => (portWords k (t z.1)).getD z.2.2.2 [])
      E (encList encUnary) := listGetDWithInput words i []
  have init : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => (z.2.2.1, ([] : List ℕ))) E
      encWalk := v.prod (const [])
  have tz : ComputableInPolyTime (fun z : X × ℕ × ℕ × ℕ => t z.1) E encUnary := ht.comp z.fst'
  have unary_bound {f : X × ℕ × ℕ × ℕ → ℕ} (hf : ComputableInPolyTime f E encUnary) :
      PolyBounded (fun z => (E z).length) f :=
    hf.polyBounded_length.mono fun z => by simp
  have size := (((PolyBounded.const 2).mul ((unary_bound n).add (unary_bound v))).add
    (PolyBounded.const 1)).add ((unary_bound tz).mul (PolyBounded.const (2*k+1)))
  have run := (foldlWith_spec (step := walkStep k step) n ds init (walkStep_poly hs)
    (fun z pre acc => acc.1 ≤ z.2.1 + z.2.2.1 ∧ acc.2.length = pre.length ∧ ∀ a ∈ acc.2, a ≤ k)
    ?_ ?_ size ?_).1
  · refine (run.fst'.prod (idxOfWithInput words run.snd')).of_enc_eq fun z => ?_
    simp only [powered, runWalk]
    congr 2
    exact congrArg (fun inst : BEq (List ℕ) => @List.idxOf _ inst _ _)
      (lawful_beq_subsingleton _ _)
  · intro z
    simp
  · intro z pre acc a _ ⟨h1, h2, h3⟩
    simp only [walkStep, List.length_cons, List.length_append, List.length_nil, List.mem_cons]
    refine ⟨(Nat.min_le_left _ _).trans (Nat.le_add_right _ _), by omega, ?_⟩
    rintro b (rfl | hb)
    · exact Nat.min_le_left _ _
    · exact h3 b hb
  · intro z pre acc hpre ⟨h1, h2, h3⟩
    rw [length_encProd]
    have hl : acc.2.length ≤ t z.1 :=
      h2 ▸ hpre.length_le.trans (getD_length k (t z.1) z.2.2.2)
    have := length_encList_unary_le hl h3
    simp only [encUnary_apply, List.length_replicate]
    omega

end General.Compressed

