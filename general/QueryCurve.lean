import QueryNodes

/-! The curve machine is ordinary interpolation on the first 3+m
residues. Its vanishing factor is the product over exactly those nodes. -/
namespace General.Compressed.ClauseField
open LineTest Cslib.Complexity Cslib.Logic.PL Finset Polynomial
variable {m q : ℕ} [Fact q.Prime]

theorem marked_interp (h : 3+m ≤ q) (u : ℕ → ℕ) (g : Read m → ZMod q)
    (hu : ∀ j : Read m, (u (finSumFinEquiv j).val : ZMod q) = g j) (x : ℕ) :
    (Residues.interp q (3+m) u x : ZMod q) =
      (Lagrange.interpolate univ (marked (ZMod.finEquiv q).toEquiv.toEmbedding h) g).eval
        (x : ZMod q) := by
  let t := marked (ZMod.finEquiv q).toEquiv.toEmbedding h
  let v : ℕ → ZMod q := fun i => i
  have inj : Set.InjOn v (range (3+m)) := by
    intro i hi j hj e
    simpa only [v,ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)] using congrArg ZMod.val e
  have E : Lagrange.interpolate univ t g =
      Lagrange.interpolate (range (3+m)) v (fun i => (u i : ZMod q)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ inj ?_ ?_
    · simpa only [card_range,card_univ,Read,Fintype.card_sum,Fintype.card_fin] using
        Lagrange.degree_interpolate_lt (s := univ) (v := t) g t.injective.injOn
    intro i hi
    let j : Read m := finSumFinEquiv.symm ⟨i,mem_range.mp hi⟩
    have e : (finSumFinEquiv j).val = i := by simp [j]
    have at_i : v i = t j := by rw [show t j = _ from marked_eq h j,e]
    rw [at_i,Lagrange.eval_interpolate_at_node g t.injective.injOn (mem_univ j),← hu j,e]
  rw [Residues.cast_interp,E]

theorem marked_nodal (h : 3+m ≤ q) (x : ℕ) :
    (Residues.product q (3+m) (fun j => Residues.sub q x j) : ZMod q) =
      Forced.zeroAt (marked (ZMod.finEquiv q).toEquiv.toEmbedding h) (x : ZMod q) := by
  rw [Residues.cast_product,← Fin.prod_univ_eq_prod_range,
    ← Equiv.prod_comp (finSumFinEquiv (m := 3) (n := m)),Forced.zeroAt,Lagrange.eval_nodal]
  refine prod_congr rfl fun j _ => ?_
  rw [Residues.cast_sub,marked_eq]

private theorem cast_a {F S : Type} [Field F] {n l D D' I : ℕ} {φ : CNF ℕ}
    (T : Nodes F S n l D I φ) (e : D = D') :
    (show Nodes F S n l D' I φ from e ▸ T).a = T.a := by subst D'; rfl

private theorem cast_k {F S : Type} [Field F] {n l D D' I : ℕ} {φ : CNF ℕ}
    (T : Nodes F S n l D I φ) (e : D = D') :
    (show Nodes F S n l D' I φ from e ▸ T).k = T.k := by subst D'; rfl

theorem scalar_axis (k A C : ℕ) (φ : CNF ℕ)
    (i : Fin (tapesN (scalarPrime k (paddedSize A C φ)) (dim (paddedSize A C φ)+1)))
    (c : Fin (dim (paddedSize A C φ)+1)) (x : ℕ) :
    let N := paddedSize A C φ
    let T := scalarNodes k φ (padded_four A C φ) (paddedSize_length A C φ)
    (Residues.interp (scalarPrime k N) (3+dim N) (nodeCoord k A C φ i.val c.val) x : Scalar k N) =
      T.a ((tapeIndex _ _).symm i).1 (x : Scalar k N) c := by
  intro N T
  have h : 3+dim N ≤ scalarPrime k N :=
    (Nat.le_add_right _ _).trans (scalar_bounds k (padded_four A C φ)).2.1
  simp only [T,scalarNodes,gridNodes,Layout.nodes,cast_a,Forced.nodes,Forced.axis]
  exact marked_interp h _ _ (fun j => nodeCoord_eq k A C φ i c j h) x

theorem scalar_scale {N : ℕ} (k : ℕ) (φ : CNF ℕ) (h : 4 ≤ N)
    (size : (encCNF φ).length ≤ N) (x : ℕ) :
    (Residues.product (scalarPrime k N) (3+dim N)
      (fun j => Residues.sub (scalarPrime k N) x j) : Scalar k N) =
        (scalarNodes k φ h size).k (x : Scalar k N) := by
  simp only [scalarNodes,gridNodes,Layout.nodes,cast_k,Forced.nodes]
  exact marked_nodal _ x

end General.Compressed.ClauseField
