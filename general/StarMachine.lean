import StarInner

/-! Compile all reads and the full local check using only the old graph's
uniform sampling maps and a predicate comparing two individual labels. -/
namespace General.Compressed
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev StarEdge := InnerKey × ℕ
abbrev encStarEdge := encProd encInner encUnary
abbrev StarCheck := StarEdge × Point × Point × Point
abbrev encStarCheck := encProd encStarEdge (encProd encPoint (encProd encPoint encPoint))

variable {m : CNF ℕ → ℕ} (G : ∀ φ, StarGame (m φ))

structure StarMachine where
  coins : ComputableInPolyTime (fun φ => (G φ).coins) encCNF encUnary
  reads : ComputableInPolyTime (fun φ => (G φ).reads) encCNF encUnary
  bits : ComputableInPolyTime (fun φ => (G φ).bits) encCNF encUnary
  center : ComputableInPolyTime (fun z : InnerKey => (G z.1).center z.2.1 z.2.2)
    encInner encUnary
  neighbor : ComputableInPolyTime (fun z : InnerKey =>
    (G z.1).neighbor z.2.1.1 z.2.1.2 z.2.2)
    encInner encUnary
  test : StarCheck → Bool
  time : ComputableInPolyTime test encStarCheck encBool
  spec : ∀ φ p r s x y a,
    test (((φ,p,r),s),List.ofFn x,List.ofFn y,List.ofFn a) = (G φ).test p r s x y a

namespace StarMachine
variable {G} (M : StarMachine G)

include M in
theorem query_poly : ComputableInPolyTime (fun z : StarEdge =>
    (G z.1.1).query z.1.2.1 z.1.2.2 z.2) encStarEdge encUnary := by
  have z : ComputableInPolyTime (fun p => p) encStarEdge encStarEdge := id'
  have k := z.fst'
  exact M.neighbor.comp (k.fst'.prod ((k.snd'.fst'.fst'.prod (M.center.comp k)).prod z.snd'))

abbrev CheckKey := InnerKey × Point × Point
abbrev encCheckKey := encProd encInner (encProd encPoint encPoint)

def check (z : CheckKey) : Bool :=
  let g := G z.1.1
  let l := g.part z.2.1
  (List.range g.reads).all fun s =>
    M.test ((z.1,s),List.ofFn (l 0),List.ofFn (l s),z.2.2)

theorem check_poly : ComputableInPolyTime M.check encCheckKey encBool := by
  let E := encProd encCheckKey encUnary
  have z : ComputableInPolyTime (fun p => p) E E := id'
  have k := z.fst'.fst'
  have b := M.bits.comp k.fst'
  have w := z.fst'.snd'.fst'
  have part := shortSlice_poly b (unary_mul' z.snd' b) b w
  have first := shortSlice_poly b (unary_mul' (const 0) b) b w
  have row := M.time.comp ((k.prod z.snd').prod (first.prod (part.prod z.fst'.snd'.snd')))
  have i : ComputableInPolyTime (fun p => p) encCheckKey encCheckKey := id'
  exact allWithInput (test := fun (y : CheckKey) s =>
    M.test ((y.1,s),List.ofFn ((G y.1.1).part y.2.1 0),
      List.ofFn ((G y.1.1).part y.2.1 s),y.2.2))
    (list := fun y => List.range (G y.1.1).reads)
    (unary_range' (M.reads.comp i.fst'.fst')) row

theorem check_eq (φ : CNF ℕ) (p : Pos) (r : ℕ) (x : Point) (a : Cube (m φ)) :
    M.check ((φ,p,r),x,List.ofFn a) =
      decide ((G φ).decode p r ((G φ).part x) = some a) := by
  simp only [check, M.spec, StarGame.decode_test]

def compile (M : StarMachine G) {A C : ℕ} {symbol : CNF ℕ → ℕ}
    (symb : ComputableInPolyTime symbol encCNF encUnary) :
    InnerMachine (fun φ => (G φ).inner (bitBudget A C φ) (symbol φ)) where
  coins := M.coins
  reads := M.reads
  symbol := symb
  width := unary_mul' M.reads M.bits
  query := M.query_poly
  read z := List.ofFn ((G z.1.1.1).extend (bitBudget A C z.1.1.1)
    ((G z.1.1.1).part z.2 z.1.2))
  read_time := by
    let E := encProd encStarEdge encPoint
    have z : ComputableInPolyTime (fun p => p) E E := id'
    have φ := z.fst'.fst'.fst'
    have b := M.bits.comp φ
    exact shortSlice_poly ((bitBudget_poly A C).comp φ) (const 0) b
      (shortSlice_poly b (unary_mul' z.fst'.snd' b) b z.snd')
  read_eq _ _ _ _ _ := rfl
  check := M.check
  check_time := M.check_poly
  check_eq _ _ _ _ _ := M.check_eq _ _ _ _ _

end StarMachine
end General.Compressed
