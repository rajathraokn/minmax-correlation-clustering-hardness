import ModRun
import Fingerprint
import EmbedCode
import LocalVerifier
import ViewTime

/-! Uniform machines for expanding each answer into field evaluations. -/
namespace General.Compressed

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

def shorten {m : ℕ} (p : ℕ) := embedCode p (@fingerprint m p)

theorem shorten_separated (m r : ℕ) :
    Separated (fieldSize m r) (@shorten m (fieldSize m r)) (1 / ((r : ℝ)+1)) :=
  embed_separated _ (fun x t => residue_lt (fieldSize_bounds m r).1.pos t (List.ofFn x))
    (fingerprint_separated (fieldSize_bounds m r).1 (fieldSize_distance m r))

theorem shorten_alphabet (m r : ℕ) :
    ∃ S : Finset (Cube m), S.card ≤ 2*((m+1)*(r+1)^2) ∧
      ∀ x t, shorten (fieldSize m r) x t ∈ S := by
  obtain ⟨S,le,mem⟩ := embed_alphabet (@fingerprint m (fieldSize m r))
    (fun x t => residue_lt (fieldSize_bounds m r).1.pos t (List.ofFn x))
  exact ⟨S,le.trans (fieldSize_bounds m r).2.2,mem⟩

namespace LocalVerifier
variable {A C : ℕ} {δ : CNF ℕ → ℝ} (V : LocalVerifier A C δ)
    (P : CNF ℕ → ℕ)

def coded (φ : CNF ℕ) := (V.test φ).expand (P φ) (shorten (P φ))

def readCode (z : AnswerInput) : Point :=
  let (φ,i,u,x) := z
  let p := P φ
  let y := V.read (φ,i,u/p,x)
  embedWord p (wordKey (Finset.univ : Word (bitBudget A C φ))) y (residue p (u%p) y)

theorem readCode_eq (φ : CNF ℕ) (i j : ℕ) (x : Cube (bitBudget A C φ)) :
    V.readCode P (φ,i,j,List.ofFn x) = List.ofFn ((V.coded P φ).answer i j x) := by
  simp only [readCode,V.spec,coded,ViewTest.expand]
  exact embed_eq (p := P φ) (fingerprint (P φ)) ((V.test φ).answer i (j / P φ) x) (j % P φ)

theorem coded_query (prime : ComputableInPolyTime P encCNF encUnary) :
    ComputableInPolyTime (fun z : CNF ℕ × ℕ × ℕ => (V.coded P z.1).query z.2.1 z.2.2)
      (encProd encCNF (encProd encUnary encUnary)) encUnary := by
  let E := encProd encCNF (encProd encUnary encUnary)
  have z : ComputableInPolyTime (fun x => x) E E := id'
  have p := prime.comp z.fst'
  have u := z.snd'.snd'
  exact unary_pair.comp ((V.query.comp (z.fst'.prod (z.snd'.fst'.prod
    (unary_div' u p)))).prod (unary_mod' u p))

theorem readCode_poly (prime : ComputableInPolyTime P encCNF encUnary) (pos : ∀ φ, 0 < P φ) :
    ComputableInPolyTime (V.readCode P) encAnswerInput encPoint := by
  have z : ComputableInPolyTime (fun x => x) encAnswerInput encAnswerInput := id'
  have p := prime.comp z.fst'
  have u := z.snd'.snd'.fst'
  have y := V.decode.comp (z.fst'.prod (z.snd'.fst'.prod
    ((unary_div' u p).prod z.snd'.snd'.snd')))
  exact embedWord_poly p ((ViewTest.labels_poly A C).comp z.fst') y
    (horner_poly p (fun x => pos x.1) (unary_mod' u p) y)

end LocalVerifier
end General.Compressed
