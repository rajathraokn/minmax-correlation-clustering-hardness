import Graph
import Mathlib.Data.Fintype.EquivFin

namespace General

variable {G : Signed} {p : V → ℕ} {R j : ℕ} {E : Eqns} {T : List (Test R)}

theorem Cost.mono (h : Cost G p j) (hj : j ≤ R) : Cost G p R := by
  intro u f inj bad
  let e := Fin.castLEEmb (Nat.succ_le_succ hj)
  exact h u (f ∘ e) (inj.comp e.injective) fun i => bad (e i)

theorem Cost.bound (h : Cost G p R) (u : V) {n : ℕ} (f : Fin n → V)
    (inj : Function.Injective f) (s : Finset (Fin n)) (hs : ∀ i ∈ s, Bad G p u (f i)) :
    s.card ≤ R := by
  by_contra! hsize
  let e := (Fin.castLEEmb hsize).trans (Fintype.equivFinOfCardEq
    (show Fintype.card s = s.card from Fintype.card_coe _)).symm.toEmbedding
  exact h u (fun i => f (e i)) (inj.comp (Subtype.val_injective.comp e.injective))
    fun i => hs _ (e i).property

theorem forced (h : Cost G p R) {a b : Node} (w : wire R a b ⊆ G) :
    p (root a) = p (root b) := by
  classical
  by_contra hab
  let f : Fin (2*R+1) → V := fun i => aux a b i.val
  have inj : Function.Injective f := by
    intro i j hij
    exact Fin.ext (by simpa [f,aux] using hij)
  let s := Finset.univ.filter fun i => p (root a) ≠ p (f i)
  have ha := h.bound (root a) f inj s fun i hi =>
    .inl ⟨.inl (w (List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,by simp [f]⟩)),
      (Finset.mem_filter.mp hi).2⟩
  have hb := h.bound (root b) f inj sᶜ fun i hi =>
    .inl ⟨.inl (w (List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,by simp [f]⟩)),
      fun eq => (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, fun he => hab (he.trans eq.symm)⟩)⟩
  rw [Finset.card_compl, Fintype.card_fin] at hb
  omega

theorem fixed (h : Cost (compile R E T) p R) :
    (∀ i : Fin (R+1), p (root (clone i.val)) = p (root (pin false))) ∧
    p (root (pin false)) ≠ p (root (pin true)) := by
  have part (i : Fin (R+1)) :
      ((root (pin true),root (clone i.val),false) :: wire R (clone i.val) (pin false)) ⊆
        compile R E T := by
    intro x hx
    apply List.mem_append.mpr
    left
    apply List.mem_append.mpr
    left
    exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,hx⟩))
  have hc (i : Fin (R+1)) := forced h (a := clone i.val) (b := pin false)
    (fun _ hx => part i (List.mem_cons.mpr (.inr hx)))
  refine ⟨hc,fun eq => h (root (pin true)) (fun i => root (clone i.val)) ?_ ?_⟩
  · intro i j hij
    exact Fin.ext (by simpa [root,clone,hub] using hij)
  · intro i
    exact .inr ⟨.inl (part i (by simp)),(hc i |>.trans eq).symm⟩

theorem nonzero (p : V → ℕ) : ¬ Cost (compile R E T) p 0 := by
  intro h
  apply h (root (pin false)) (fun _ => root (pin true)) (by intro i j _; omega)
  exact fun _ => .inl ⟨.inl (by simp [compile,frame]), (fixed (h.mono (Nat.zero_le R))).2⟩

theorem extract (h : Cost (compile R E T) p R) :
    ∃ f : Hub → Bool, (∀ b, f (.inl b) = b) ∧ (∀ a b, (a,b) ∈ E → f a = f b) ∧
      ∀ t ∈ T, ∃ i, f (key (t.2 i)) = f (key t.1) := by
  let f (a : Hub) := decide (p (root (pin false)) ≠ p (root (hub a)))
  refine ⟨f,?_,?_,?_⟩
  · intro b
    cases b
    · exact decide_eq_false (not_not.mpr rfl)
    · exact decide_eq_true (fixed h).2
  · intro a b hab
    have eq := forced h (a := hub a) (b := hub b) fun _ hx =>
      List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (List.mem_flatMap.mpr ⟨(a,b),hab,hx⟩))))
    simp only [f,eq]
  · intro t ht
    have sub : emit t ⊆ compile R E T := fun _ hx =>
      List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨t,ht,hx⟩))
    have ec := forced h (a := center t) (b := hub (key t.1))
      fun _ hx => sub (List.mem_append.mpr (.inl hx))
    by_contra! hne
    apply h (root (center t)) _ (leaf_inj t)
    intro i
    have part : ((root (center t),root (leaf t i),true) ::
        wire R (leaf t i) (hub (key (t.2 i)))) ⊆ compile R E T :=
      fun _ hx => sub (List.mem_append.mpr (.inr (List.mem_flatMap.mpr ⟨i,by simp,hx⟩)))
    have el := forced h (a := leaf t i) (b := hub (key (t.2 i)))
      fun _ hx => part (List.mem_cons.mpr (.inr hx))
    refine .inl ⟨.inl (part (by simp)),fun eq => hne i ?_⟩
    have e := el.symm.trans (eq.symm.trans ec)
    simp only [f,e]

end General
