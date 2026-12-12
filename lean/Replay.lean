import Lean.CoreM
import Lean.Replay

/-!
Replay all project declarations in one kernel environment containing only
the external imports. The modules are read with their private proof bodies.
The checker is a separate executable and is never imported by the proof.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut todo := [`Griffith]
  let mut seen : NameSet := {}
  let mut external : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  for _ in [:10000] do
    let name :: rest := todo | break
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    let path ← findOLean name
    let paths := #[path, OLeanLevel.server.adjustFileName path, OLeanLevel.private.adjustFileName path]
    let parts ← readModuleDataParts paths
    let some (data, _) := parts.back? | throw <| IO.userError s!"Missing private data for {name}"
    let some (header, _) := parts[0]? | throw <| IO.userError s!"Missing imports for {name}"
    for i in header.imports do
      if (`Griffith).isPrefixOf i.module then todo := i.module :: todo
      else external := external.insert i.module
    for ci in data.constants do
      if let some old := decls[ci.name]? then
        IO.println s!"Repeated name checked for identical content: {ci.name}"
        unless old == ci do throw <| IO.userError s!"Conflicting declarations for {ci.name}"
      decls := decls.insert ci.name ci
    IO.println s!"Read {name} ({data.constants.size} declarations)"
  unless todo.isEmpty do throw <| IO.userError "Incomplete traversal"
  unless seen.toList.length == 38 do throw <| IO.userError "Check the count of Griffith modules"
  let imports := external.toList.toArray.map fun m => ({module := m} : Import)
  let env ← importModules imports {} 0
  for m in env.header.moduleNames do
    if (`Griffith).isPrefixOf m then throw <| IO.userError s!"Unexpected base module {m}"
  let base := env.toKernelEnv
  for (n, _) in decls do
    if (base.find? n).isSome then throw <| IO.userError s!"Already present in base environment: {n}"
  let checked ← base.replay decls
  for (n, _) in decls do
    if (checked.find? n).isNone then throw <| IO.userError s!"Missing after replay: {n}"
  IO.println s!"Kernel replay passed for {decls.size} distinct declarations from {seen.toList.length} modules."

