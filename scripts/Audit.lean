import Lean
import Astra
import Hardness

/-!
# Audit of every declaration of this repository

Run by `scripts/check.sh`, from a copy of `scripts/` in a temporary folder, as
`lake env lean -DwarningAsError=true Audit.lean`.

The modules of this repository are found by where their compiled files are, not by the names of
their declarations: they are the modules whose `.olean` file lies in the same build directory as
`Astra.olean`, that is `.lake/build/lib/lean`. With the imports above these are the core library
(`Astra` and `Astra.*`) and the three modules in frontier/ (`Exact`, `Time` and `Hardness`).

1. No declaration in these modules, whatever its name (private and auto-generated ones included),
   is an axiom.
2. The dependency closure of all their other declarations, followed through types and values
   (proofs included), contains no `unsafe` or `partial` constant and no axiom other than
   `propext`, `Classical.choice` and `Quot.sound`. The closure is computed here, not with Lean's
   `collectAxioms`. "Other" excludes the `unsafe` and `partial` declarations of these modules;
   the only ones are those Lean generates for compiled code (`_unsafe_rec`, `ctorIdx._impl`),
   which are printed. Step 2 shows that nothing else uses them, and the source guard in
   `scripts/check.sh` rejects the keywords `unsafe` and `partial`.
3. It prints the modules, and those that no other module of this repository imports, which
   `scripts/check.sh` compares with the source files and uses for `leanchecker --fresh`.

`scripts/check.sh` requires the lines starting with `Audit:` in the output.
-/

open Lean

namespace Audit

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

def closure (env : Environment) (roots : Array Name) : Closure := Id.run do
  let mut res : Closure := {}
  let mut stack := roots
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
        unless res.constants.contains m do stack := stack.push m
  return res

def names (ns : Array Name) : String :=
  " ".intercalate (ns.map toString |>.qsort (· < ·)).toList

end Audit

open Lean Elab Command Audit in
run_cmd do
  let env ← getEnv
  -- This repository's build directory, where Lean finds Astra.olean.
  let some dir := (← findOLean `Astra).parent | throwError "no build directory for Astra"
  let dir := (← IO.FS.realPath dir).toString ++ "/"
  let header := env.header
  let mut ours : Std.HashSet Nat := {}
  for h : i in [:header.moduleNames.size] do
    let file ← IO.FS.realPath (← findOLean header.moduleNames[i])
    if file.toString.startsWith dir then ours := ours.insert i
  if ours.isEmpty then throwError "no module of this repository found"
  let modules := ours.toArray.map (header.moduleNames[·]!)
  -- Modules that no other module of this repository imports.
  let imported := ours.fold (init := ({} : NameSet)) fun s i =>
    header.moduleData[i]!.imports.foldl (fun s imp => s.insert imp.module) s
  let tops := modules.filter (!imported.contains ·)
  -- The declarations of these modules.
  let mut decls : Array Name := #[]
  let mut roots : Array Name := #[]
  let mut theorems := 0
  let mut aux : Array Name := #[]
  let mut bad : Array Name := #[]
  for (n, ci) in env.constants do
    let some idx := env.getModuleIdxFor? n | continue
    unless ours.contains idx.toNat do continue
    decls := decls.push n
    if ci matches .thmInfo _ then theorems := theorems + 1
    if ci matches .axiomInfo _ then bad := bad.push n
    if ci.isUnsafe || ci.isPartial then aux := aux.push n else roots := roots.push n
  unless bad.isEmpty do
    throwError "axioms declared in this repository: {bad}"
  let c := closure env roots
  unless c.missing.isEmpty do
    throwError "constants missing from the environment: {c.missing}"
  unless c.unsafeOrPartial.isEmpty do
    throwError "unsafe or partial constants used by declarations of this repository: \
      {c.unsafeOrPartial}"
  let extra := c.axioms.filter (!allowedAxioms.contains ·)
  unless extra.isEmpty do
    throwError "axioms outside {allowedAxioms}: {extra}"
  logInfo s!"Audit: modules: {names modules}"
  logInfo s!"Audit: top modules: {names tops}"
  logInfo s!"Audit: {decls.size} declarations in {modules.size} modules, {theorems} of them \
    theorems, none an axiom"
  logInfo s!"Audit: {c.constants.size} constants in the dependency closure of the \
    {roots.size} declarations that are neither unsafe nor partial, none unsafe or partial; \
    axioms {allowedAxioms.filter c.axioms.contains}"
  logInfo s!"Audit: unsafe or partial declarations, used by none of these: {names aux}"
