import Lean
import Hardness

/-!
# Checks of the three main theorems

Run by `scripts/check.sh`, from a copy of `scripts/` in a temporary folder, as
`lake env lean -DwarningAsError=true Verify.lean`.

1. Each main theorem is a theorem: a `def`, `opaque`, `unsafe def` or `partial def` of the same
   name fails.
2. Its dependency closure, followed through the types and values of all constants (proofs
   included), the constructors of inductive types and the rules of recursors, contains no
   `unsafe` or `partial` constant and no axiom other than `propext`, `Classical.choice` and
   `Quot.sound`. The closure is computed here; Lean's `collectAxioms` (`#print axioms`) is not
   used, because for imported constants it reads axiom lists stored in the `.olean` files.
3. The CSLib and CSLib Frontier theorems that the proof composes, and `fromCNF_poly` and
   `fromCNF_gap`, are theorems in that closure.
4. The statements, written out below independently of frontier/Hardness.lean, are the types of the
   three theorems (up to definitional unfolding, as Lean checks an `example`).
5. It prints the statements with `#check`.

`scripts/check.sh` requires the lines starting with `Verify:` in the output.
-/

open Lean

namespace Check

/-- The axioms the proofs may use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants a constant refers to: through its type and value, the constructors of an
inductive type, the inductive type of a constructor, and the rules of a recursor. -/
def references (ci : ConstantInfo) : Array Name :=
  match ci with
  | .axiomInfo v => v.type.getUsedConstants
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .quotInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => v.type.getUsedConstants.push v.induct
  | .recInfo v =>
    v.rules.foldl (fun acc r => acc ++ r.rhs.getUsedConstants) (v.type.getUsedConstants ++ v.all.toArray)

/-- The dependency closure of some constants. -/
structure Closure where
  constants : NameSet := {}
  axioms : Array Name := #[]
  unsafeOrPartial : Array Name := #[]
  missing : Array Name := #[]

def closure (env : Environment) (roots : List Name) : Closure := Id.run do
  let mut res : Closure := {}
  let mut stack : Array Name := roots.toArray
  while !stack.isEmpty do
    let n := stack.back!
    stack := stack.pop
    if res.constants.contains n then continue
    res := { res with constants := res.constants.insert n }
    match env.find? n with
    | none => res := { res with missing := res.missing.push n }
    | some ci =>
      if ci.isUnsafe || ci.isPartial then
        res := { res with unsafeOrPartial := res.unsafeOrPartial.push n }
      if ci matches .axiomInfo _ then
        res := { res with axioms := res.axioms.push n }
      for m in references ci do
        unless res.constants.contains m do
          stack := stack.push m
  return res

/-- Throw an error unless the closure has no missing, unsafe or partial constants and no axioms
outside `allowedAxioms`; return the axioms it uses, in the order of `allowedAxioms`. -/
def checkClosure (what : MessageData) (c : Closure) : Elab.Command.CommandElabM (List Name) := do
  unless c.missing.isEmpty do
    throwError "{what} refers to constants missing from the environment: {c.missing}"
  unless c.unsafeOrPartial.isEmpty do
    throwError "{what} depends on unsafe or partial constants: {c.unsafeOrPartial}"
  let extra := c.axioms.filter (!allowedAxioms.contains ·)
  unless extra.isEmpty do
    throwError "{what} depends on axioms outside {allowedAxioms}: {extra}"
  return allowedAxioms.filter c.axioms.contains

end Check

open Lean Elab Command Check in
run_cmd do
  let env ← getEnv
  let main := [``Astra.Frontier.gap_hard, ``Astra.Frontier.complete_minmax_npHard,
               ``Astra.Frontier.approx_implies_P_eq_NP]
  for n in main do
    let some (.thmInfo _) := env.find? n | throwError "{n} is not a theorem"
    let c := closure env [n]
    let axs ← checkClosure m!"{n}" c
    logInfo s!"Verify: theorem {n}: {c.constants.size} constants in its dependency closure, \
      none unsafe or partial; axioms {axs}"
  let all := closure env main
  let axs ← checkClosure m!"the main theorems" all
  logInfo s!"Verify: the three main theorems: {all.constants.size} constants in their dependency \
    closure, none unsafe or partial; axioms {axs}"
  -- The results that frontier/Hardness.lean composes.
  for n in [``Cslib.Complexity.PositiveOneInExactThreeSATThree_npHard,
            ``Cslib.Complexity.ThreeSAT_npHard,
            ``Cslib.Complexity.ThreeExactCoverRegular.computableInPolyTime_reduce3Reg,
            ``Astra.Frontier.fromCNF_poly,
            ``Astra.Frontier.fromCNF_gap] do
    let some (.thmInfo _) := env.find? n | throwError "{n} is not a theorem"
    unless all.constants.contains n do throwError "{n} is not used by the main theorems"
    logInfo s!"Verify: theorem {n} is in the closure of the main theorems"

/-! The three statements, written out independently of frontier/Hardness.lean. -/

example : ∀ (A : Set Astra.Matrix),
    (∀ G : Astra.Matrix, Astra.Complete G → Astra.opt G = 2 → G ∈ A) →
    (∀ G : Astra.Matrix, Astra.Complete G → Astra.opt G = 3 → G ∉ A) →
    Cslib.Complexity.NPHard Astra.Frontier.encMatrix A :=
  @Astra.Frontier.gap_hard

example : Cslib.Complexity.NPHard Astra.Frontier.encMatrix
    {G : Astra.Matrix | Astra.Complete G ∧ Astra.opt G ≤ 2} :=
  @Astra.Frontier.complete_minmax_npHard

example : ∀ (a d : Nat), 2 * a < 3 * d →
    ∀ (value : Astra.Matrix → Nat),
    Turing.MultiTapeTM.ComputableInPolyTime value Astra.Frontier.encMatrix Cslib.Encoding.encNat →
    (∀ G : Astra.Matrix, Astra.Complete G → Astra.opt G ≤ value G ∧ value G * d ≤ Astra.opt G * a) →
    ∀ {α : Type} (enc : α ↪ List Bool), Cslib.Complexity.P enc = Cslib.Complexity.NP enc :=
  @Astra.Frontier.approx_implies_P_eq_NP

run_cmd Lean.logInfo "Verify: the three statements match the ones written out in scripts/Verify.lean"

#check Astra.Frontier.gap_hard
#check Astra.Frontier.complete_minmax_npHard
#check Astra.Frontier.approx_implies_P_eq_NP
