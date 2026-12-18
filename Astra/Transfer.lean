import Astra.Encoding
import Astra.Objective
import Astra.Soundness

namespace Astra

def pull {V W : Type} (f : V → W) (P : Setoid W) : Setoid V where
  r x y := P.r (f x) (f y)
  iseqv := ⟨fun _ => P.iseqv.refl _, P.iseqv.symm, P.iseqv.trans⟩

private theorem count_map {V W : Type} (l : List V) (f : V → W) (p : W → Prop) :
    count (l.map f) p = count l (fun x => p (f x)) := by
  classical
  induction l with
  | nil => rfl
  | cons x l ih => simp [count_cons, ih]

structure Presentation {E T : Type} (I : Instance E T) where
  enum : Enum (Vertex I)
  entry : Vertex I → Vertex I → Bool
  correct : ∀ x y, entry x y = true ↔ near I x y

namespace Presentation
variable {E T : Type} {I : Instance E T} (R : Presentation I)

def matrix : Matrix := R.enum.all.map fun x => R.enum.all.map (R.entry x)

@[simp] theorem matrix_length : R.matrix.length = R.enum.all.length := by simp [matrix]

@[simp] theorem row_length (i : Nat) (hi : i < R.matrix.length) :
    R.matrix[i].length = R.enum.all.length := by simp [matrix]


def vertex (i : Index R.matrix) : Vertex I :=
  R.enum.all[i.val]'(by simpa using i.isLt)

noncomputable def index (x : Vertex I) : Index R.matrix := by
  classical
  exact ⟨R.enum.all.idxOf x, by simpa using List.idxOf_lt_length_of_mem (R.enum.mem x)⟩

@[simp] theorem vertex_index (x) : R.vertex (R.index x) = x := by
  classical
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem (R.enum.mem x))

@[simp] theorem index_vertex (i) : R.index (R.vertex i) = i := by
  classical
  apply Fin.ext
  exact R.enum.nodup.idxOf_getElem i.val (by simpa using i.isLt)

theorem vertex_list : (List.finRange R.matrix.length).map R.vertex = R.enum.all := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_map, List.getElem_finRange]
  rfl

theorem positive_iff (i j : Index R.matrix) :
    positive R.matrix i j ↔ near I (R.vertex i) (R.vertex j) := by
  unfold positive
  rw [List.getElem?_eq_getElem (by simpa using j.isLt), Option.some.injEq]
  change (R.matrix[i.val][j.val]'_) = true ↔ _
  simp [matrix, vertex, R.correct]

theorem complete : Complete R.matrix := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
  · simp
  · rw [R.positive_iff]; exact near_self _ _
  · rw [R.positive_iff, R.positive_iff, near_symm]

theorem load_eq (P : Setoid (Index R.matrix)) (i : Index R.matrix) :
    loadAt R.matrix P i = error R.enum (pull R.index P) (R.vertex i) := by
  unfold error
  rw [← R.vertex_list, count_map]
  apply congrArg (count _)
  funext j
  change (¬ (positive R.matrix i j ↔ P.r i j)) =
    (¬ (near I (R.vertex i) (R.vertex j) ↔
      P.r (R.index (R.vertex i)) (R.index (R.vertex j))))
  rw [R.positive_iff, R.index_vertex, R.index_vertex]

theorem transfer (k : Nat) :
    opt R.matrix ≤ k ↔ ∃ P, Budget R.enum P k := by
  rw [opt_le]
  constructor
  · rintro ⟨P,hP⟩
    refine ⟨pull R.index P, fun x => ?_⟩
    have h := cost_le.mp hP (R.index x)
    rwa [R.load_eq, R.vertex_index] at h
  · rintro ⟨P,hP⟩
    refine ⟨pull R.vertex P, cost_le.mpr fun i => ?_⟩
    rw [R.load_eq]
    have eq : pull R.index (pull R.vertex P) = P := by
      have he : (fun x y => P.r (R.vertex (R.index x)) (R.vertex (R.index y))) = P.r := by
        simp
      have ext (A B : Setoid (Vertex I)) (h : A.r = B.r) : A = B := by
        cases A; cases B; congr
      exact ext _ _ he
    rw [eq]
    exact hP _

end Presentation

namespace RXC3
variable {n : Nat} (R : RXC3 n)

def presentation : Presentation R.toInstance := ⟨R.enum, R.entry, R.entry_correct⟩

theorem complete : Complete R.matrix := R.presentation.complete

theorem transfer (k : Nat) : opt R.matrix ≤ k ↔ ∃ P, Budget R.enum P k :=
  R.presentation.transfer k

end RXC3
end Astra
