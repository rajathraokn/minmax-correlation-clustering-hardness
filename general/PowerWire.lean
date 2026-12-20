import WireNumber
import WireTime
import CslibFrontier.Foundations.Combinatorics.Expander.Power
import CslibFrontier.Foundations.Combinatorics.Expander.Loops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds

/-! A powered port is a list of base ports. Store the return ports in
reverse traversal order. Caps on the two outputs bound malformed inputs. -/
namespace General.Compressed

open Turing.MultiTapeTM

abbrev encStep := encProd encUnary encPos

def portList {k t : ℕ} (a : Fin t → Fin k) := List.ofFn fun i => (a i).val

def portWords (k t : ℕ) := tuples (List.range k) t

def walkStep (k : ℕ) (step : Step) (n : ℕ) (s : ℕ × List ℕ) (d : ℕ) : ℕ × List ℕ :=
  let v := step (n,s.1,d)
  (min n v.1, min k v.2 :: s.2)

def runWalk (k : ℕ) (step : Step) (n v : ℕ) (ds : List ℕ) :=
  ds.foldl (walkStep k step n) (v,[])

def powered (k : ℕ) (step : Step) (t : ℕ) : Step := fun z =>
  let words := portWords k t
  let out := runWalk k step z.1 z.2.1 (words.getD z.2.2 [])
  (out.1,words.idxOf out.2)

end General.Compressed
