import LineSurface
import TagBundle

/-! Interpolate coordinate slices to obtain a polynomial of bounded
total degree. The field only needs room for this preliminary degree. -/
namespace General.Compressed.LineTest
open Finset Polynomial
variable {F : Type} [Field F] {n d : ℕ}

theorem eval_basis_sum (r : Fin (d+1) ↪ F) {p : F[X]} (hp : p.natDegree ≤ d) (t : F) :
    p.eval t = ∑ i, (Lagrange.basis univ r i).eval t * p.eval (r i) := by
  have eq : p = Lagrange.interpolate univ r (fun i => p.eval (r i)) := by
    refine Lagrange.eq_interpolate_of_eval_eq _ r.injective.injOn ?_ (fun _ _ => rfl)
    rw [card_univ,Fintype.card_fin]
    by_cases hz : p = 0
    · simp [hz]
    exact (natDegree_lt_iff_degree_lt hz).mp (Nat.lt_succ_of_le hp)
  conv_lhs => rw [eq,Lagrange.interpolate_apply,eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [eval_mul,eval_C,mul_comm]

def shiftNodes (r : Fin (d+1) ↪ F) (t : F) : Fin (d+1) ↪ F :=
  ⟨fun i => r i - t,fun _ _ h => r.injective (sub_left_inj.mp h)⟩

theorem interpolate_line (r : Fin (d+1) ↪ F) (g : Vec F n → F)
    (exactAt : ∀ s : Fin (d+1) ↪ F, ∀ x y, g x = predict s g x y)
    (x y : Vec F n) : Low d (fun t => g (x+t • y)) := by
  let P := Lagrange.interpolate univ r (fun i => g (x+r i • y))
  have hd : P.natDegree ≤ d := by
    by_cases hz : P = 0
    · simp [hz]
    have h : P.degree < ((univ : Finset (Fin (d+1))).card : WithBot ℕ) :=
      Lagrange.degree_interpolate_lt _ r.injective.injOn
    rw [card_univ,Fintype.card_fin] at h
    exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr h)
  refine ⟨P,hd,fun t => ?_⟩
  let s := shiftNodes r t
  have e := eval_basis_sum s (p := P.comp (X + C t))
    (by rw [natDegree_comp,natDegree_X_add_C,mul_one]; exact hd) 0
  have u (i) : P.eval (s i + t) = g (x+s i • y+t • y) := by
    rw [add_assoc,← add_smul,show s i + t = r i from sub_add_cancel _ _]
    exact Lagrange.eval_interpolate_at_node _ r.injective.injOn (mem_univ i)
  simp only [eval_comp,eval_add,eval_X,eval_C,zero_add,u] at e
  change P.eval t = g (x+t • y)
  rw [e,exactAt s (x+t • y) y]
  simp only [predict,mix,add_right_comm x]

theorem tensor (r : Fin (d+1) ↪ F) (g : Vec F n → F)
    (low : ∀ x y, Low d (fun t : F => g (x+t • y))) :
    ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ n*(d+1) ∧ word P = g := by
  induction n with
  | zero =>
    exact ⟨MvPolynomial.C (g 0),by simp,funext fun x => by
      rw [word,MvPolynomial.eval_C,Subsingleton.elim x 0]⟩
  | succ n ih =>
    let cons := fun (t : F) (x : Vec F n) => (Fin.cons t x : Vec F (n+1))
    have step (i : Fin (d+1)) (x y : Vec F n) :
        Low d (fun t : F => g (cons (r i) (x+t • y))) := by
      have e (t : F) : cons (r i) (x+t • y) = cons (r i) x + t • cons 0 y := by
        funext j
        cases j using Fin.cases <;> simp [cons]
      simp_rw [e]
      exact low _ _
    choose Q hQ eq using fun i => ih (fun x => g (cons (r i) x)) (step i)
    refine ⟨ClauseField.combine r Q,?_,?_⟩
    · simpa only [Fintype.card_fin,Nat.succ_mul] using ClauseField.totalDegree_combine r Q hQ
    funext x
    let tail := x ∘ Fin.succ
    have split (t : F) : cons 0 tail + t • cons 1 0 = cons t tail := by
      funext j
      cases j using Fin.cases <;> simp [cons]
    have atx : cons (x 0) tail = x := by
      funext j
      cases j using Fin.cases <;> simp [cons,tail]
    obtain ⟨p,hp,ev⟩ := low (cons 0 tail) (cons 1 0)
    simp only [split] at ev
    have e : p.eval (x 0) = g x := (ev _).trans (congrArg g atx)
    rw [← e,eval_basis_sum r hp (x 0)]
    rw [word,ClauseField.combine,map_sum]
    refine sum_congr rfl fun i _ => ?_
    have eqi : MvPolynomial.eval (x ∘ Fin.succ) (Q i) = g (cons (r i) tail) :=
      congrFun (eq i) tail
    rw [map_mul,MvPolynomial.eval_rename,eqi,ev,ClauseField.tagBasis,map_prod,
      Lagrange.basis,eval_prod]
    simp [Lagrange.basisDivisor]

end General.Compressed.LineTest
