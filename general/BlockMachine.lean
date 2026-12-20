import BlockQueryTime
import BlockCheckTime
import BlockInstance

/-! Compile all four parameters and all three local operations from
the same input. Neither the finite-field proof nor a choice of witnesses
is an input to any of these machines. -/
namespace General.Compressed.ClauseField.BlockPlan
open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

set_option exponentiation.threshold 1700
set_option maxHeartbeats 1300000
variable (P : BlockPlan)

section
variable (U : CNF ℕ → ℕ → BlockInput) (m : CNF ℕ → ℕ) (A C : ℕ)
  (coins reads bits block : CNF ℕ → ℕ)

def raw (φ : CNF ℕ) :
    Inner (m φ) (bitBudget A C φ) where
  coins := coins φ
  reads := reads φ
  symbol := bits φ
  width := block φ
  query p := (U φ p.1).ask p.2
  answer p _ a x := (U φ p.1).read (bitBudget A C φ) a (List.ofFn x)
  decode p v x := (U φ p.1).decode (m φ) v (List.ofFn x)

def rawMachine (uniform : BlockInput.Uniform encTapeKey (fun z => U z.1 z.2))
    (hm : ComputableInPolyTime m encCNF encUnary)
    (coins_time : ComputableInPolyTime coins encCNF encUnary)
    (reads_time : ComputableInPolyTime reads encCNF encUnary)
    (bits_time : ComputableInPolyTime bits encCNF encUnary)
    (block_time : ComputableInPolyTime block encCNF encUnary) : InnerMachine (raw U m A C coins reads bits block) where
  coins := coins_time
  reads := reads_time
  symbol := bits_time
  width := block_time
  query := by
    have z := fst encInner encUnary
    exact (uniform.pull (z.fst'.prod z.snd'.fst'.fst')).ask_time
      z.snd'.fst'.snd' z.snd'.snd' (snd _ _)
  read z := List.ofFn ((U z.1.1.1 z.1.1.2.1.1).read
    (bitBudget A C z.1.1.1) z.1.2 z.2)
  read_time := by
    have a := fst (encProd encInner encUnary) encPoint
    have z := a.fst'
    exact (uniform.pull (z.fst'.prod z.snd'.fst'.fst')).read_time
      ((bitBudget_poly A C).comp z.fst') a.snd' (snd _ _)
  read_eq _ _ _ _ _ := rfl
  check z := (U z.1.1 z.1.2.1.1).compareGuess
    (m z.1.1) z.1.2.2 z.2.1 z.2.2
  check_time := by
    have z := fst encInner (encProd encPoint encPoint)
    have a := snd encInner (encProd encPoint encPoint)
    exact (uniform.pull (z.fst'.prod z.snd'.fst'.fst')).check_time
      (hm.comp z.fst') z.snd'.snd' a.fst' a.snd'
  check_eq φ p r x a := BlockInput.compareGuess_eq (U φ p.1) (m φ) r (List.ofFn x) a

end

noncomputable def inner :=
  raw (input P) (scalarWidth P.A P.C) P.A P.C (coins P) (reads P) (bits P) (block P)

noncomputable def machine : InnerMachine (inner P) :=
  rawMachine (input P) (scalarWidth P.A P.C) P.A P.C (coins P) (reads P) (bits P) (block P)
    (uniform P) (verifiedOuter P.A P.C).dim (coins_time P) (reads_time P) (bits_time P) (block_time P)

end General.Compressed.ClauseField.BlockPlan
