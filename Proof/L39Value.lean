import L39Linked
import Mathlib.Order.Lattice.Nat

open Lean Elab Command

elab "recheck_a225551_definition_39" : command => do
  let base ← getEnv
  let checked ← Command.liftIO do
    let archivePath ← findOLean `OMAStatements.S_oeis_a225551
    let (archive, _) ← readModuleData archivePath
    let name := `OMA.S_oeis_a225551.a
    let some (.defnInfo info) := archive.constants.find? (·.name == name) |
      throw <| IO.userError "Missing original a225551 definition"
    let entries : Std.HashMap Name ConstantInfo := ({} : Std.HashMap Name ConstantInfo).insert name (.defnInfo info)
    let next ← base.replay entries
    IO.println "Replayed the original a225551 definition through the kernel"
    pure next
  setEnv checked

recheck_a225551_definition_39
