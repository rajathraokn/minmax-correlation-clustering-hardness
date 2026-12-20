import Pairing

/-! Reindex edge occurrences in a repeated game. Equality of endpoint
histograms follows from equality of sums for every edge observable.
This keeps all parallel occurrences and also handles empty lists. -/
namespace General.Compressed

open Cslib.PCP.Encoded LabelCoverRepetition

variable {E F A B : Type} [Fintype E] [Fintype F] {k : ℕ}

private theorem freq_sum (e : E → Arc A B) (y : ℕ) :
    freq e y = ∑ i, if (e i).dst = y then (1:ℝ) else 0 :=
  (Finset.sum_boole _ _).symm

theorem weight_cons (e : E → Arc A B) (h : F → Arc (Fin k → A) (Fin k → B))
    (i j : E) (x y : F) :
    weight (fun p : E × F => consEdge (e p.1) (h p.2)) ((i,x),(j,y)) =
      weight e (i,j) * weight h (x,y) := by
  let c (p : E × F) := consEdge (e p.1) (h p.2)
  have counts (s t : ℕ) : freq c (Nat.pair s t) = freq e s * freq h t := by
    rw [freq_sum,freq_sum,freq_sum,Fintype.sum_prod_type,Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun u _ => ?_
    simp only [c,consEdge,Nat.pair_eq_pair]
    by_cases h₁ : (e a).dst = s <;> simp [h₁]
  have factors (s t : ℕ) : coeff c (Nat.pair s t) = coeff e s * coeff h t := by
    simp only [coeff,counts,Fintype.card_prod,Nat.cast_mul]
    rw [div_mul_div_comm,one_mul]
    congr 1
    ring
  change weight c ((i,x),(j,y)) = _
  have dst (a : E) (u : F) : (c (a,u)).dst = Nat.pair (e a).dst (h u).dst := rfl
  simp only [weight,dst,Nat.pair_eq_pair,factors]
  by_cases h₁ : (e i).dst = (e j).dst <;> by_cases h₂ : (h x).dst = (h y).dst <;>
    simp [h₁,h₂]

private theorem collision_reindex [DecidableEq B] (e : E → Arc A B) (h : F → Arc A B)
    (same : ∀ t : Arc A B → ℝ, (∑ i, t (e i)) = ∑ j, t (h j)) (f g : ℕ → A) :
    collision e f g = collision h f g := by
  have card : (Fintype.card E : ℝ) = Fintype.card F := by
    simpa using same (fun _ => 1)
  have eq (s : ℕ) : coeff e s = coeff h s := by
    rw [coeff,coeff,card,freq_sum,freq_sum,
      same (fun a => if a.dst = s then (1:ℝ) else 0)]
  let score (a b : Arc A B) :=
    (if a.dst = b.dst then coeff h a.dst else 0) *
      (if a.constraint (f a.src) = b.constraint (g b.src) then (1:ℝ) else 0)
  simp only [collision,Fintype.sum_prod_type,weight,eq]
  change (∑ i, ∑ j, score (e i) (e j)) = ∑ i, ∑ j, score (h i) (h j)
  rw [same (fun a => ∑ j, score a (e j))]
  exact Finset.sum_congr rfl (fun i _ => same (score (h i)))

theorem collision_succ [DecidableEq B] (G : Graph (A → B)) (k : ℕ)
    (f g : ℕ → Fin (k+1) → A) :
    collision (LabelCoverRepetition.pow (k+1) G).edges.get f g =
      collision (fun p : Fin G.edges.length × Fin (LabelCoverRepetition.pow k G).edges.length =>
        consEdge (G.edges.get p.1) ((LabelCoverRepetition.pow k G).edges.get p.2)) f g := by
  apply collision_reindex
  intro t
  rw [Fintype.sum_prod_type]
  rw [show (∑ i, t ((LabelCoverRepetition.pow (k+1) G).edges.get i)) =
    ((LabelCoverRepetition.pow (k+1) G).edges.map t).sum from Fin.sum_univ_fun_getElem _ _,
    edges_pow_succ,List.sum_map_flatMap]
  rw [← Fin.sum_univ_fun_getElem]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [List.map_map]
  exact (Fin.sum_univ_fun_getElem _ _).symm

end General.Compressed
