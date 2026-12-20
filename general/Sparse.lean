import Graph
import Mathlib.Data.Nat.Find

namespace General

/-- Every nonempty induced subgraph has a vertex with at most two neighbors. -/
def TwoDegenerate (G : Signed) := ∀ S : Set V, S.Nonempty →
  ∃ u ∈ S, ∃ a b : V, ∀ v ∈ S, ∀ sign, Adj G u v sign → v = a ∨ v = b

def NegativeStar (G : Signed) (n : ℕ) :=
  ∃ c : V, ∃ f : Fin n → V, Function.Injective f ∧ (∀ i, f i ≠ c) ∧
    ∀ a b, Adj G a b false ↔ ∃ i, (a = c ∧ b = f i) ∨ (b = c ∧ a = f i)

def Sparse (G : Signed) (n : ℕ) := Simple G ∧ TwoDegenerate G ∧ NegativeStar G n

variable {R : ℕ} {E : Eqns} {T : List (Test R)}

private def rank : V → ℕ
  | .inr _ => 0
  | .inl (.inr (_,0,_)) => 2
  | .inl (.inl (.inl true)) => 2
  | _ => 1

private def later : V → V × V
  | .inr (a,b,_) => (root a,root b)
  | .inl (.inr (l,_,_)) =>
      let c := root (.inr (l,0,l.headD (0,0)))
      (c,c)
  | _ => (root (pin true),root (pin true))

private theorem posRank (a : Node) : 0 < rank (root a) := by
  rcases a with ((b|_)|⟨_,i,_⟩)
  · cases b <;> decide
  · exact Nat.zero_lt_succ _
  · cases i <;> exact Nat.zero_lt_succ _

private theorem orientation {a b s} (h : (a,b,s) ∈ compile R E T) :
    (rank a < rank b ∧ (b = (later a).1 ∨ b = (later a).2)) ∨
    (rank b < rank a ∧ (a = (later b).1 ∨ a = (later b).2)) := by
  rcases plain h with h|⟨i,h⟩|⟨x,y,i,_,h|h⟩|⟨t,_,i,h⟩ <;>
    simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl,rfl,rfl⟩ := h
  · exact .inl ⟨by decide,.inl rfl⟩
  · exact .inr ⟨by exact Nat.lt_succ_self 1,.inl rfl⟩
  · exact .inr ⟨posRank x,.inl rfl⟩
  · exact .inr ⟨posRank y,.inr rfl⟩
  · exact .inr ⟨by exact Nat.lt_succ_self 1,.inl rfl⟩

theorem sparse : Sparse (compile R E T) (R+1) := by
  classical
  refine ⟨simple,?_,?_⟩
  · intro S h
    have H : ∃ n, ∃ v ∈ S, rank v = n := ⟨_,h.choose,h.choose_spec,rfl⟩
    obtain ⟨u,hu,eq⟩ := Nat.find_spec H
    refine ⟨u,hu,(later u).1,(later u).2,?_⟩
    intro v hv b adj
    have le : rank u ≤ rank v := eq.trans_le (Nat.find_min' H ⟨v,hv,rfl⟩)
    rcases adj with a|a
    · exact ((orientation a).resolve_right (fun p => le.not_gt p.1)).2
    · exact ((orientation a).resolve_left (fun p => le.not_gt p.1)).2
  · refine ⟨root (pin true),fun i => root (clone i.val),?_,?_,?_⟩
    · intro i j h
      exact Fin.ext (by simpa [root,clone,hub] using h)
    · intro i
      simp [root,clone,pin,hub]
    · have edge (i : Fin (R+1)) :
          (root (pin true),root (clone i.val),false) ∈ compile R E T :=
        List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_cons.mpr
          (.inr (List.mem_flatMap.mpr ⟨i.val,List.mem_range.mpr i.isLt,by simp⟩))))))
      intro a b
      constructor
      · rintro (h|h) <;> obtain ⟨i,rfl,rfl⟩ := neg h
        · exact ⟨i,.inl ⟨rfl,rfl⟩⟩
        · exact ⟨i,.inr ⟨rfl,rfl⟩⟩
      · rintro ⟨i,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
        · exact .inl (edge i)
        · exact .inr (edge i)

end General
