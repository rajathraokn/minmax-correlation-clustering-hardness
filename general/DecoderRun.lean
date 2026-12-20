import Decoder
import LocalVerifier

/-! Compile one check per incident port into a uniform verifier.
The three primitive operations compute one query, read one local
answer and check one decoded symbol against the claimed symbol. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

abbrev Port := CNF ℕ × ℕ × ℕ × ℕ
abbrev encPort := encProd encCNF (encProd encUnary (encProd encUnary encUnary))
abbrev portCheck := encProd encPort encPoint
abbrev portQuery := encProd encPort encUnary

structure PortMachine {A C : ℕ} {m : CNF ℕ → ℕ}
    (D : ∀ φ, Decoder (m φ) (bitBudget A C φ)) where
  locs : ComputableInPolyTime (fun φ => (D φ).locs) encCNF encUnary
  coins : ComputableInPolyTime (fun φ => (D φ).coins) encCNF encUnary
  degree : ComputableInPolyTime (fun φ => (D φ).degree) encCNF encUnary
  reads : ComputableInPolyTime (fun φ => (D φ).reads) encCNF encUnary
  read : (Port × ℕ) × Point → Point
  read_time : ComputableInPolyTime read (encProd portQuery encPoint) encPoint
  read_eq : ∀ φ i r d j (x : Cube (bitBudget A C φ)),
    read (((φ,i,r,d),j),List.ofFn x) = List.ofFn
      ((D φ).answer ((D φ).route i d) r j ((D φ).block (List.ofFn x) d))
  query : ComputableInPolyTime (fun z : Port × ℕ =>
    let (φ,i,r,d) := z.1
    let pos := (D φ).route i d
    Nat.pair pos.1 ((D φ).query pos r z.2)) portQuery encUnary
  check : ComputableInPolyTime (fun z : Port × Point =>
    let (φ,i,r,d) := z.1
    decide ((D φ).decode ((D φ).route i d) r ((D φ).block z.2 d) = some ((D φ).guess z.2)))
    portCheck encBool

namespace PortMachine
variable {A C : ℕ} {m : CNF ℕ → ℕ}
    {D : ∀ φ, Decoder (m φ) (bitBudget A C φ)} (M : PortMachine D)

def splitSlot (D : ∀ φ, Decoder (m φ) (bitBudget A C φ)) (z : CNF ℕ × ℕ × ℕ) :
    Port × ℕ :=
  let (φ,a,b) := z
  ((φ,a % (D φ).locs,a / (D φ).locs,b / (D φ).reads),b % (D φ).reads)

include M in
theorem split_poly : ComputableInPolyTime (splitSlot D)
    (encProd encCNF (encProd encUnary encUnary)) portQuery := by
  let E := encProd encCNF (encProd encUnary encUnary)
  have z : ComputableInPolyTime (fun x => x) E E := id'
  have l := M.locs.comp z.fst'
  have q := M.reads.comp z.fst'
  have a := z.snd'.fst'
  have b := z.snd'.snd'
  exact (z.fst'.prod ((unary_mod' a l).prod ((unary_div' a l).prod
    (unary_div' b q)))).prod (unary_mod' b q)

def readAt (z : AnswerInput) : Point :=
  M.read (splitSlot D (z.1,z.2.1,z.2.2.1),z.2.2.2)

theorem readAt_poly : ComputableInPolyTime M.readAt encAnswerInput encPoint := by
  have z : ComputableInPolyTime (fun x => x) encAnswerInput encAnswerInput := id'
  exact M.read_time.comp ((M.split_poly.comp (z.fst'.prod (z.snd'.fst'.prod
    z.snd'.snd'.fst'))).prod z.snd'.snd'.snd')

theorem readAt_eq (φ : CNF ℕ) (a b : ℕ) (x : Cube (bitBudget A C φ)) :
    M.readAt (φ,a,b,List.ofFn x) = List.ofFn ((D φ).composed.answer a b x) :=
  M.read_eq _ _ _ _ _ _

include M in
theorem accept_poly : ComputableInPolyTime
    (fun z : ViewInput => (D z.1).accept z.2.1 z.2.2) encViewInput encBool := by
  let test := fun z : ViewInput => fun d =>
    !decide ((D z.1).decode ((D z.1).route (z.2.1 % (D z.1).locs) d)
      (z.2.1 / (D z.1).locs) ((D z.1).block z.2.2 d) = some ((D z.1).guess z.2.2))
  have z := fst encViewInput encUnary
  have a := z.snd'.fst'
  have l := M.locs.comp z.fst'
  have check := bool_not.comp (M.check.comp
    ((z.fst'.prod ((unary_mod' a l).prod ((unary_div' a l).prod
      (snd encViewInput encUnary)))).prod z.snd'.snd'))
  have t := bool_not.comp (anyWithInput (test := test)
    (unary_range' (M.degree.comp (fst encCNF (encProd encUnary encPoint)))) check)
  simpa [Decoder.accept,List.all_eq_not_any_not,test,Function.comp_def] using t

end PortMachine
end General.Compressed
