import StarShape
import StarPrimitives

namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

variable {m : CNF ℕ → ℕ} {G : ∀ φ, StarGame (m φ)} (H : ∀ φ, StarShape (G φ))

structure ShapeMachine where
  count : ComputableInPolyTime (fun z : CNF ℕ × Pos => (H z.1).count z.2)
    (encProd encCNF encPos) encUnary
  degree : ComputableInPolyTime (fun z : CNF ℕ × Pos => (H z.1).degree z.2)
    (encProd encCNF encPos) encUnary

namespace ShapeMachine

def row (z : InnerKey) : InnerKey := (z.1,z.2.1,(H z.1).row z.2.1 z.2.2)
def edge (z : StarEdge) : StarEdge :=
  (row H z.1, (H z.1.1).port z.1.2.1 z.1.2.2 z.2)

variable {H} (N : ShapeMachine H) (M : StarPrimitives G)

include N in
theorem row_poly : ComputableInPolyTime (row H) encInner encInner := by
  have z : ComputableInPolyTime (fun k => k) encInner encInner := id'
  have p := z.snd'.fst'
  exact z.fst'.prod (p.prod (unary_mod' z.snd'.snd' (N.count.comp (z.fst'.prod p))))

include N M in
theorem edge_poly : ComputableInPolyTime (edge H) encStarEdge encStarEdge := by
  have z : ComputableInPolyTime (fun k => k) encStarEdge encStarEdge := id'
  have r := N.row_poly.comp z.fst'
  have v := M.center.comp r
  have d := N.degree.comp (r.fst'.prod (r.snd'.fst'.fst'.prod v))
  exact r.prod (unary_mod' z.snd' d)

theorem budget_poly {t n : CNF ℕ → ℕ}
    (ht : ComputableInPolyTime t encCNF encUnary)
    (hn : ComputableInPolyTime n encCNF encUnary) :
    ComputableInPolyTime (fun φ => Sampling.budget (t φ) (n φ)) encCNF encUnary :=
  unary_mul' (unary_mul' (const 16) ((unary_pow 2).comp ht)) hn

def expand (N : ShapeMachine H) (M : StarPrimitives G) {t : CNF ℕ → ℕ}
    (time : ComputableInPolyTime t encCNF encUnary) (ht : ∀ φ, 0 < t φ) :
    StarPrimitives (fun φ => (H φ).expand (t φ) (ht φ)) where
  coins := budget_poly time M.coins
  reads := budget_poly time M.reads
  bits := M.bits
  center := M.center.comp N.row_poly
  neighbor := by
    have z : ComputableInPolyTime (fun k => k) encInner encInner := id'
    have p := z.snd'.fst'
    have d := N.degree.comp (z.fst'.prod p)
    exact M.neighbor.comp (z.fst'.prod (p.prod (unary_mod' z.snd'.snd' d)))
  project z := M.project (edge H z.1,z.2)
  project_time := M.project_time.comp (((N.edge_poly M).comp
    (fst encStarEdge encPoint)).prod (snd encStarEdge encPoint))
  project_spec _ _ _ _ _ := M.project_spec _ _ _ _ _
  value z := M.value (edge H z.1,z.2)
  value_time := M.value_time.comp (((N.edge_poly M).comp
    (fst encStarEdge encPoint)).prod (snd encStarEdge encPoint))
  value_spec _ _ _ _ _ := M.value_spec _ _ _ _ _

end ShapeMachine
end General.Compressed
