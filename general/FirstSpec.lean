import ViewPrefix

namespace General.Compressed.NandCode

variable {m w i R : ℕ} {c : NandCode} {port : ℕ → ℕ → ℕ}
    {T : ViewTest m} {ok : ℕ → Point → Bool}

/-- A multi-output evaluator on the m bits of the local view alone.
An answer port may name any input or gate. Only accepting views need
correct answer bits. -/
structure Evaluates (c : NandCode) (port : ℕ → ℕ → ℕ) (w : ℕ) (T : ViewTest m)
    (ok : ℕ → Point → Bool) (i : ℕ) : Prop where
  valid : WF c
  inputs : c.1 = m
  accept : ∀ x : Cube c.1, output c x = ok i (List.ofFn x)
  bound : ∀ j < T.slots, ∀ a < min w m, port j a < wires c
  answer : ∀ x : Cube c.1, ∀ y : Decoder.ValidView m ok i, List.ofFn x = List.ofFn y.val →
    ∀ j < T.slots, ∀ a, ∀ ha : a < min w m,
      wire (trace c x) (port j a) = T.answer i j y.val ⟨a,(lt_min_iff.mp ha).2⟩

theorem Evaluates.first (h : Evaluates c port w T ok i) (hw : 0 < w) (hr : 0 < R)
    (short : ∀ j x, Short w (T.answer i j x)) :
    FirstCopy (firstCheck c T.slots R w m port) w R m T ok i := by
  let n := offset T.slots R w m
  have hn : T.slots*R*w ≤ n := visible_le hw
  refine ⟨enforce_wires_wf (shift_wf n h.valid) (first_range hr hn h.bound),?_,?_,?_⟩
  · change n+c.1 = _
    rw [h.inputs]
    exact offset_eq hw
  · intro y
    obtain ⟨u,hu⟩ := ofFn_surj (List.ofFn y.val) c.1 (by rw [List.length_ofFn,h.inputs])
    let p := copyBits (fun j => T.answer i j y.val) R w n
    have hp : p.length = n := by simp [p,copyBits]
    obtain ⟨x,hx⟩ := ofFn_surj (p ++ List.ofFn u) (n+c.1) (by simp [hp])
    have read (j : ℕ) (hj : j < T.slots) (r : ℕ) (hr' : r < R)
        (a : ℕ) (ha : a < min w m) :
        wire (List.ofFn x) ((j*R+r)*w+a) = T.answer i j y.val ⟨a,(lt_min_iff.mp ha).2⟩ := by
      rw [hx]
      exact copy_read _ hn hj hr' ha _
    have acc : output (firstCheck c T.slots R w m port) x = true := by
      apply (first_iff h.valid hr hn h.bound hp x u hx).mpr
      refine ⟨by rw [h.accept,hu]; exact y.property, fun j hj a ha => ?_⟩
      exact (read j hj 0 hr a ha).trans (h.answer u y hu j hj a ha).symm
    exact ⟨⟨x,acc⟩,fun j hj r hr' => symbol_of_read _ (short _ _) (read j hj r hr')⟩
  · intro x
    let z : Cube (n+c.1) := x.val
    obtain ⟨u,hp,hu⟩ := glue_split n c.1 _ rfl z
    obtain ⟨acc,read⟩ := (first_iff h.valid hr hn h.bound hp z u hu).mp x.property
    obtain ⟨y,hy⟩ := ofFn_surj (List.ofFn u) m (by rw [List.length_ofFn,h.inputs])
    rw [h.accept, ← hy] at acc
    let v : Decoder.ValidView m ok i := ⟨y,acc⟩
    refine ⟨v,fun j hj => symbol_of_read _ (short _ _) (fun a ha => ?_)⟩
    exact (read j hj a ha).trans (h.answer u v hy.symm j hj a ha)

end General.Compressed.NandCode
