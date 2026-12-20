import ViewTest

/-! A uniform table compiler for families of view tests. The machine
enumerates tapes and slots in unary and, for every arc, tabulates the
answer map over the canonical list of all labels. The label enumeration is
polynomial because the dimension is bounded by `scale N`. -/
namespace General.Compressed.ViewTest

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {X : Type} {ι : X ↪ List Bool} {m N : X → ℕ}

/-- The arc tables of a view test, written via the canonical label list. -/
theorem edges_arcData_eq {k : ℕ} (T : ViewTest k) (q : ℕ → ℕ → ℕ) (a : ℕ → ℕ → Point → Point)
    (hq : ∀ i j, q i j = T.query i j)
    (ha : ∀ i j (y : Cube k), a i j (List.ofFn y) = List.ofFn (T.answer i j y)) :
    T.game.edges.map arcData =
      (List.range T.tapes).flatMap fun i => (List.range T.slots).map fun j =>
        (i, q i j, (canon (tuples [false,true] k)).map fun w => (w, a i j w)) := by
  change T.edges.map arcData = _
  rw [cube_canon]
  simp only [edges, List.map_flatMap, List.map_map]
  apply List.flatMap_congr
  intro i _
  apply List.map_congr_left
  intro j _
  simp only [Function.comp_apply, arcData, arc, wordKey, List.map_map, hq]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply List.map_congr_left
  intro y _
  simp [ha]

/-- For arbitrary inputs with unary dimension and size,
with the dimension bounded by `scale` of the size. -/
theorem tables_general (T : ∀ x, ViewTest (m x))
    (q : X × ℕ × ℕ → ℕ) (ans : X × ℕ × ℕ × Point → Point)
    (dim : ComputableInPolyTime m ι encUnary)
    (size : ComputableInPolyTime N ι encUnary)
    (pos : ∀ x, 2 ≤ N x) (bound : ∀ x, m x ≤ scale (N x))
    (tapes : ComputableInPolyTime (fun x => (T x).tapes) ι encUnary)
    (slots : ComputableInPolyTime (fun x => (T x).slots) ι encUnary)
    (query : ComputableInPolyTime q (encProd ι (encProd encUnary encUnary)) encUnary)
    (answer : ComputableInPolyTime ans
      (encProd ι (encProd encUnary (encProd encUnary encPoint))) encPoint)
    (query_eq : ∀ x i j, q (x,i,j) = (T x).query i j)
    (ans_eq : ∀ x i j (y : Cube (m x)),
      ans (x,i,j,List.ofFn y) = List.ofFn ((T x).answer i j y)) :
    ComputableInPolyTime (fun x => (T x).game.edges.map arcData) ι (encList encArcData) := by
  have labels : ComputableInPolyTime (fun x => canon (tuples [false,true] (m x))) ι (encList encPoint) :=
    canon_poly point_compare (cube_poly dim size pos bound)
  let E1 := encProd ι encUnary
  let E2 := encProd E1 encUnary
  let E3 := encProd E2 encPoint
  have p : ComputableInPolyTime (fun z => z) E2 E2 := id'
  have r : ComputableInPolyTime (fun z => z) E3 E3 := id'
  have row : ComputableInPolyTime (fun z : ((X × ℕ) × ℕ) × Point =>
      (z.2, ans (z.1.1.1, z.1.1.2, z.1.2, z.2))) E3 (encProd encPoint encPoint) :=
    r.snd'.prod (answer.comp (r.fst'.fst'.fst'.prod (r.fst'.fst'.snd'.prod
      (r.fst'.snd'.prod r.snd'))))
  have table := mapWithInput (f := fun (z : (X × ℕ) × ℕ) (w : Point) =>
      (w, ans (z.1.1, z.1.2, z.2, w)))
    (list := fun z : (X × ℕ) × ℕ => canon (tuples [false,true] (m z.1.1)))
    (labels.comp p.fst'.fst') row
  have arc : ComputableInPolyTime (fun z : (X × ℕ) × ℕ =>
      ((z.1.2, q (z.1.1, z.1.2, z.2),
        (canon (tuples [false,true] (m z.1.1))).map fun w => (w, ans (z.1.1, z.1.2, z.2, w)))
        : ArcData)) E2 encArcData :=
    p.fst'.snd'.prod ((query.comp (p.fst'.fst'.prod (p.fst'.snd'.prod p.snd'))).prod table)
  have inner := mapWithInput (f := fun (y : X × ℕ) (j : ℕ) =>
      ((y.2, q (y.1, y.2, j),
        (canon (tuples [false,true] (m y.1))).map fun w => (w, ans (y.1, y.2, j, w))) : ArcData))
    (list := fun y : X × ℕ => List.range (T y.1).slots)
    (unary_range' (slots.comp (fst ι encUnary))) arc
  have outer := flatMapWithInput (f := fun (x : X) (i : ℕ) =>
      (List.range (T x).slots).map fun j =>
        ((i, q (x, i, j),
          (canon (tuples [false,true] (m x))).map fun w => (w, ans (x, i, j, w))) : ArcData))
    (list := fun x => List.range (T x).tapes)
    (unary_range' tapes) inner
  have eq (x : X) := edges_arcData_eq (T x) (fun i j => q (x,i,j)) (fun i j w => ans (x,i,j,w))
    (query_eq x) (ans_eq x)
  simp_rw [eq]
  exact outer

theorem paddedSize_two (A C : ℕ) (φ : CNF ℕ) : 2 ≤ paddedSize A C φ :=
    (by decide : 2 ≤ 4).trans ((cutoffN_four A C).trans (paddedSize_large A C φ))

theorem bitBudget_le (A C : ℕ) (φ : CNF ℕ) : bitBudget A C φ ≤ scale (paddedSize A C φ) := by
    obtain ⟨_,_,h,_⟩ := source_scale_large (A := A) (C := C) (N := paddedSize A C φ)
      (paddedSize_large A C φ)
    have hj : 1 ≤ sourceRounds C := by unfold sourceRounds; omega
    refine le_trans ?_ h
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right A hj)

theorem labels_poly (A C : ℕ) :
    ComputableInPolyTime (fun φ => wordKey (Finset.univ : Word (bitBudget A C φ)))
      encCNF encBits := by
  have t := canon_poly point_compare (cube_poly (bitBudget_poly A C)
    (paddedSize_poly A C) (paddedSize_two A C) (bitBudget_le A C))
  simp_rw [cube_canon] at t
  exact t

/-- The uniform table compiler for view tests at the bit budget. -/
theorem tables_poly {A C : ℕ} (T : ∀ φ : CNF ℕ, ViewTest (bitBudget A C φ))
    (q : CNF ℕ × ℕ × ℕ → ℕ) (ans : CNF ℕ × ℕ × ℕ × Point → Point)
    (tapes : ComputableInPolyTime (fun φ => (T φ).tapes) encCNF encUnary)
    (slots : ComputableInPolyTime (fun φ => (T φ).slots) encCNF encUnary)
    (query : ComputableInPolyTime q (encProd encCNF (encProd encUnary encUnary)) encUnary)
    (answer : ComputableInPolyTime ans
      (encProd encCNF (encProd encUnary (encProd encUnary encPoint))) encPoint)
    (query_eq : ∀ φ i j, q (φ,i,j) = (T φ).query i j)
    (ans_eq : ∀ φ i j (x : Cube (bitBudget A C φ)),
      ans (φ,i,j,List.ofFn x) = List.ofFn ((T φ).answer i j x)) :
    ComputableInPolyTime (fun φ => (T φ).game.edges.map arcData) encCNF (encList encArcData) := by
  exact tables_general T q ans (bitBudget_poly A C) (paddedSize_poly A C) (paddedSize_two A C) (bitBudget_le A C)
    tapes slots query answer query_eq ans_eq

end General.Compressed.ViewTest

