import ViewTest

/-! A verifier can reject local answers. Replace each invalid code by
the first accepting code on this tape. If a tape admits no code the
whole input is a NO instance and requires a separate game. -/
namespace General.Compressed.ViewTest
open Turing.MultiTapeTM ComputableInPolyTime

variable {m : ℕ} (T : ViewTest m) (accept : ℕ → Point → Bool)

def available : Bool :=
  ! (List.range T.tapes).any fun i => ! (wordKey (Finset.univ : Word m)).any (accept i)

theorem available_iff : T.available accept = true ↔
    ∀ i < T.tapes, ∃ x : Cube m, accept i (List.ofFn x) = true := by
  simp [available,wordKey,bits,List.any_eq_false]

def repair (i : ℕ) (x : Cube m) : Cube m :=
  ((x :: bits (Finset.univ : Word m)).find? (accept i ∘ List.ofFn)).getD x

theorem repair_eq (i : ℕ) (x : Cube m) (h : accept i (List.ofFn x) = true) :
    repair accept i x = x := by simp [repair,h]

private theorem find_valid {α : Type} (P : α → Bool) (x : α) (l : List α)
    (h : ∃ a ∈ l, P a = true) : P ((l.find? P).getD x) = true := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : P a = true
    · simp [ha]
    · simp [ha]
      apply ih
      obtain ⟨b,hb,hb'⟩ := h
      exact ⟨b,(List.mem_cons.mp hb).resolve_left (by rintro rfl; contradiction),hb'⟩

theorem repair_valid (h : T.available accept = true) {i : ℕ} (hi : i < T.tapes)
    (x : Cube m) : accept i (List.ofFn (repair accept i x)) = true := by
  obtain ⟨y,hy⟩ := (T.available_iff accept).mp h i hi
  exact find_valid (fun z => accept i (List.ofFn z)) x _ ⟨y,by simp [bits],hy⟩

def totalize : ViewTest m :=
  { T with answer := fun i j x => T.answer i j (repair accept i x) }

def Accepting (v : ℕ → Cube m) := ∀ i < T.tapes, accept i (List.ofFn (v i)) = true

def HasProof : Prop :=
  ∃ (proof view : ℕ → Cube m), T.Accepting accept view ∧
    ∀ i < T.tapes, ∀ j < T.slots, T.answer i j (view i) = proof (T.query i j)

def SoundOnViews (δ : ℝ) : Prop :=
  ∀ (proof view : ℕ → Cube m), T.Accepting accept view →
    (((List.range T.tapes).map fun i => T.hits proof i (view i)).sum : ℝ) ≤
      δ * (T.tapes * T.slots : ℕ)

theorem totalize_yes (h : T.HasProof accept) :
    T.available accept = true ∧ (T.totalize accept).Perfect := by
  obtain ⟨p,v,hv,agree⟩ := h
  refine ⟨(T.available_iff accept).mpr (fun i hi => ⟨v i,hv i hi⟩),p,v,?_⟩
  intro i hi j hj
  change T.answer i j (repair accept i (v i)) = p (T.query i j)
  rw [repair_eq accept i _ (hv i hi),agree i hi j hj]

theorem totalize_no {δ : ℝ} (h : T.available accept = true)
    (hs : T.SoundOnViews accept δ) : (T.totalize accept).Robust δ :=
  fun p v => hs p (fun i => repair accept i (v i)) (fun _ hi => T.repair_valid accept h hi _)


def repairWord (words : Bits) (P : Point → Bool) (x : Point) :=
  ((x :: words).find? P).getD x

theorem repair_word (i : ℕ) (x : Cube m) :
    repairWord (wordKey (Finset.univ : Word m)) (accept i) (List.ofFn x) =
      List.ofFn (repair accept i x) := by
  unfold repairWord wordKey repair
  rw [← List.map_cons,List.find?_map]
  cases (x :: bits (Finset.univ : Word m)).find? (accept i ∘ List.ofFn) <;> rfl

variable {X : Type} {ι : X ↪ List Bool} {width : X → ℕ}
    {U : ∀ a, ViewTest (width a)} {P : X → ℕ → Point → Bool}

theorem available_poly
    (tapes : ComputableInPolyTime (fun a => (U a).tapes) ι encUnary)
    (words : ComputableInPolyTime (fun a => wordKey (Finset.univ : Word (width a))) ι encBits)
    (check : ComputableInPolyTime (fun z : X × ℕ × Point => P z.1 z.2.1 z.2.2)
      (encProd ι (encProd encUnary encPoint)) encBool) :
    ComputableInPolyTime (fun a => (U a).available (P a)) ι encBool := by
  let V := encProd ι encUnary
  have b := fst V encPoint
  exact bool_not.comp (anyWithInput (test := fun a i =>
    !(wordKey (Finset.univ : Word (width a))).any (P a i)) (unary_range' tapes)
    (bool_not.comp (anyWithInput (test := fun z : X × ℕ => P z.1 z.2)
      (words.comp (fst ι encUnary))
      (check.comp (b.fst'.prod (b.snd'.prod (snd V encPoint)))))))

theorem repairWord_poly {W : X → Bits}
    (words : ComputableInPolyTime W ι encBits)
    (check : ComputableInPolyTime (fun z : X × ℕ × Point => P z.1 z.2.1 z.2.2)
      (encProd ι (encProd encUnary encPoint)) encBool) :
    ComputableInPolyTime (fun z : X × ℕ × Point => repairWord (W z.1) (P z.1 z.2.1) z.2.2)
      (encProd ι (encProd encUnary encPoint)) encPoint := by
  let V := encProd ι (encProd encUnary encPoint)
  have z : ComputableInPolyTime (fun x => x) V V := id'
  have b := fst V encPoint
  exact optionGetDWithInput (findWithInput
    (test := fun z : X × ℕ × Point => P z.1 z.2.1)
    (cons' z.snd'.snd' (words.comp z.fst'))
    (check.comp (b.fst'.prod (b.snd'.fst'.prod (snd V encPoint))))) z.snd'.snd'

end General.Compressed.ViewTest
