import StarMachine

/-! Primitive queries return a tagged bit string. The empty string denotes
rejection, including when a successful output has zero bits. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def tagged {k : ℕ} : Option (Cube k) → Point
  | none => []
  | some a => true :: List.ofFn a

theorem tagged_injective {k : ℕ} : Function.Injective (tagged (k := k)) := by
  intro x y
  cases x <;> cases y <;> simp [tagged,List.ofFn_injective.eq_iff]

abbrev EdgeLabel := StarEdge × Point
abbrev encEdgeLabel := encProd encStarEdge encPoint

variable {m : CNF ℕ → ℕ} (G : ∀ φ, StarGame (m φ))

structure StarPrimitives where
  coins : ComputableInPolyTime (fun φ => (G φ).coins) encCNF encUnary
  reads : ComputableInPolyTime (fun φ => (G φ).reads) encCNF encUnary
  bits : ComputableInPolyTime (fun φ => (G φ).bits) encCNF encUnary
  center : ComputableInPolyTime (fun z : InnerKey => (G z.1).center z.2.1 z.2.2)
    encInner encUnary
  neighbor : ComputableInPolyTime (fun z : InnerKey =>
    (G z.1).neighbor z.2.1.1 z.2.1.2 z.2.2) encInner encUnary
  project : EdgeLabel → Point
  project_time : ComputableInPolyTime project encEdgeLabel encPoint
  project_spec : ∀ φ p r s x, project (((φ,p,r),s),List.ofFn x) =
    tagged ((G φ).projection p r s x)
  value : EdgeLabel → Point
  value_time : ComputableInPolyTime value encEdgeLabel encPoint
  value_spec : ∀ φ p r s x, value (((φ,p,r),s),List.ofFn x) =
    tagged ((G φ).value p r s x)

namespace StarPrimitives
variable {G} (M : StarPrimitives G)

def compare (z : StarCheck) :=
  let v := M.project (z.1,z.2.2.1)
  decide (v = M.project ((z.1.1,0),z.2.1)) &&
    (!decide (v = []) && decide (M.value (z.1,z.2.2.1) = true :: z.2.2.2))

theorem time : ComputableInPolyTime M.compare encStarCheck encBool := by
  have z : ComputableInPolyTime (fun p => p) encStarCheck encStarCheck := id'
  have y := z.fst'.prod z.snd'.snd'.fst'
  have p := M.project_time.comp y
  have q := M.project_time.comp ((z.fst'.fst'.prod (const 0)).prod z.snd'.fst')
  exact bool_and' (decide_eq' p q) (bool_and' (bool_not.comp (decide_eq' p (const [])))
    (decide_eq' (M.value_time.comp y) (cons' (const true) z.snd'.snd'.snd')))

theorem spec (φ : CNF ℕ) (p : Pos) (r s : ℕ) (x y : Cube (G φ).bits) (a : Cube (m φ)) :
    M.compare (((φ,p,r),s),List.ofFn x,List.ofFn y,List.ofFn a) =
      (G φ).test p r s x y a := by
  apply Bool.eq_iff_iff.mpr
  simp only [compare, M.project_spec, M.value_spec, Bool.and_eq_true, decide_eq_true_eq,
    tagged_injective.eq_iff, StarGame.test, StarGame.output_iff]
  cases (G φ).projection p r s y <;> cases (G φ).value p r s y <;>
    simp [tagged,List.ofFn_injective.eq_iff]

def machine (M : StarPrimitives G) : StarMachine G where
  coins := M.coins
  reads := M.reads
  bits := M.bits
  center := M.center
  neighbor := M.neighbor
  test := M.compare
  time := M.time
  spec := M.spec

end StarPrimitives
end General.Compressed
