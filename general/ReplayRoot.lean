import LeanChecker

/- The local module list is already known. Use the same entry point as
leanchecker without rescanning all upstream packages for each name. -/
#eval show IO Unit from do
  let some names ← IO.getEnv "CC_REPLAY_MODULES"
    | throw (IO.userError "missing local module list")
  for name in names.splitOn " " do
    if name.isEmpty then throw (IO.userError "empty module name")
    IO.println s!"replaying {name}"
    replayFromImports name.toName
