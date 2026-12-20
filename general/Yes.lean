import Graph

/-! Cost bounds for the Boolean coloring and the single-cluster coloring. -/
namespace General
variable {R : ℕ} {E : Eqns} {T : List (Test R)}

/-- In the compiled orientation, only the pin edge or a star edge can be cut. -/
private def Cut (T : List (Test R)) (f : Hub → Bool) (u v : V) :=
  (u = root (pin false) ∧ v = root (pin true)) ∨
    ∃ t ∈ T, ∃ i, u = root (center t) ∧ v = root (leaf t i) ∧
      f (key (t.2 i)) ≠ f (key t.1)

private theorem cut_of_bad (f : Hub → Bool)
    (hc : ∀ i, val f (clone i) = val f (pin false))
    (hp : ∀ b, val f (pin b) = b)
    (hf : ∀ a b, (a,b) ∈ E → f a = f b)
    {u v : V} (h : Bad (compile R E T) (paint f) u v) : Cut T f u v ∨ Cut T f v u := by
  have pos {a b : V} (he : (a,b,true) ∈ compile R E T) (hne : paint f a ≠ paint f b) :
      Cut T f a b := by
    rcases shape he hc hf with h|⟨_,h⟩|⟨x,y,i,eq,h|h⟩|⟨t,ht,i,h⟩ <;> simp at h
    · exact .inl h
    · obtain ⟨rfl,rfl⟩ := h
      exact (hne rfl).elim
    · obtain ⟨rfl,rfl⟩ := h
      exact (hne (congrArg Bool.toNat eq.symm)).elim
    · refine .inr ⟨t,ht,i,h.1,h.2,?_⟩
      obtain ⟨rfl,rfl⟩ := h
      exact fun heq => hne (congrArg Bool.toNat heq.symm)
  have no_neg {a b : V} (he : (a,b,false) ∈ compile R E T) : paint f a ≠ paint f b := by
    obtain ⟨i,rfl,rfl⟩ := neg he
    change (val f (pin true)).toNat ≠ (val f (clone i.val)).toNat
    simp [hc, hp]
  rcases h with ⟨h|h,ne⟩|⟨h|h,eq⟩
  · exact .inl (pos h ne)
  · exact .inr (pos h ne.symm)
  · exact (no_neg h eq).elim
  · exact (no_neg h eq.symm).elim

theorem yes (f : Hub → Bool)
    (hc : ∀ i, val f (clone i) = val f (pin false))
    (hp : ∀ b, val f (pin b) = b)
    (hf : ∀ a b, (a,b) ∈ E → f a = f b)
    (ht : ∀ t ∈ T, ∀ i j, i ≠ j → f (key (t.2 i)) ≠ f (key t.1) →
      f (key (t.2 j)) = f (key t.1)) :
    Cost (compile R E T) (paint f) 1 := by
  have unique {u v w : V} (hv : Bad (compile R E T) (paint f) u v)
      (hw : Bad (compile R E T) (paint f) u w) : v = w := by
    rcases cut_of_bad f hc hp hf hv with
      (⟨rfl,rfl⟩|⟨t,hm,i,rfl,rfl,hi⟩)|(⟨rfl,rfl⟩|⟨t,hm,i,rfl,rfl,hi⟩)
    all_goals
      rcases cut_of_bad f hc hp hf hw with
        (⟨h,rfl⟩|⟨s,_,j,h,rfl,hj⟩)|(⟨rfl,h⟩|⟨s,_,j,rfl,h,hj⟩) <;>
        simp [root, pin, hub, center, leaf] at h
      try rfl
    · obtain rfl := code_inj h.1
      have : i = j := by
        by_contra ne
        exact hj (ht t hm i j ne hi)
      rw [this]
    · obtain rfl := code_inj h.1
      rfl
  intro u y inj bad
  exact (show (0 : Fin (1+1)) ≠ 1 by decide) (inj (unique (bad 0) (bad 1)))

/-- All negative edges are indexed by the R+1 clones. -/
theorem upper : Cost (compile R E T) (fun _ => 0) (R+1) := by
  classical
  intro u y inj bad
  let neighbor (i : Fin (R+1)) :=
    if u = root (pin true) then root (clone i.val) else root (pin true)
  have cover (j) : ∃ i, y j = neighbor i := by
    rcases bad j with ⟨_,hne⟩|⟨h|h,_⟩
    · exact (hne rfl).elim
    · obtain ⟨i,hu,hy⟩ := neg h
      exact ⟨i, by simp [neighbor, hu, hy]⟩
    · obtain ⟨i,hy,hu⟩ := neg h
      exact ⟨i, by simp [neighbor, hu, hy, root, clone, pin, hub]⟩
  choose idx hs using cover
  obtain ⟨i,j,hne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt idx (by simp)
  exact hne (inj (by rw [hs i, hs j, eq]))

end General
