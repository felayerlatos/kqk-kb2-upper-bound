import L38AllQ
import Lean.Replay
import Mathlib.Data.Int.ConditionallyCompleteOrder
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Data.Int.SuccPred
import Mathlib.Data.Int.Star
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Data.Nat.Cast.Order.Ring

open Lean Elab Command

/-!
Recheck only the proof dependency cone of two archived theorems.
Reading ModuleData below does not import the archived environments.
Only the official Lean.Environment.replay adds declarations, by
kernel checking them in the current light rule environment.
-/
namespace OMA.S_oeis_a225551.SolLower39

private def legacyInputs39 : List System.FilePath :=
  ["../../odd-cap/.build/CappedClock.olean",
   "../../three-retreat/.build/CornerHold.olean",
   "../../three-retreat/.build/RefugeThree.olean",
   "../../contact-refuge/.build/JointLower.olean",
   "../../centre-budget/.build/OMAStatements/S_oeis_a225551.olean"]

private def libraryParts39 : List Name :=
  [`Mathlib.Algebra.Order.SuccPred, `Mathlib.Data.Nat.Cast.Order.Ring]

private partial def proofCone39 (base : Environment)
    (catalog : Std.HashMap Name ConstantInfo) (pending : List Name)
    (selected : Std.HashMap Name ConstantInfo := {}) (missing : NameSet := {}) :
    IO (Std.HashMap Name ConstantInfo × NameSet) := do
  match pending with
  | [] => pure (selected,missing)
  | key :: rest =>
    if key == `sorryAx then
      throw <| IO.userError "Selected archive contains sorryAx"
    if (base.find? key).isSome || selected.contains key || missing.contains key then
      proofCone39 base catalog rest selected missing
    else
      let some info := catalog[key]? |
        proofCone39 base catalog rest selected (missing.insert key)
      if info.isUnsafe || info.isPartial then
        throw <| IO.userError s!"Unsafe or partial archive constant: {key}"
      match info with
      | .axiomInfo _ => throw <| IO.userError s!"Refusing to insert an axiom: {key}"
      | _ =>
        let extra := match info with
          | .inductInfo i => i.all
          | .ctorInfo i => [i.induct]
          | _ => []
        proofCone39 base catalog (info.getUsedConstantsAsSet.toList ++ extra ++ rest)
          (selected.insert key info) missing

elab "recheck_kqk_archive_39" : command => do
  let base ← getEnv
  let next ← Command.liftIO do
    let mut all : Std.HashMap Name ConstantInfo := {}
    for path in legacyInputs39 do
      let (data, _) ← readModuleData path
      for info in data.constants do
        all := all.insert info.name info
    for moduleName in libraryParts39 do
      let path ← findOLean moduleName
      let server := OLeanLevel.server.adjustFileName path
      let priv := OLeanLevel.private.adjustFileName path
      let archive ← readModuleDataParts #[path,server,priv]
      let some tail := archive.back? | throw <| IO.userError s!"No data for {moduleName}"
      let part := tail.1
      for info in part.constants do
        all := all.insert info.name info
    let (selected,missing) ← proofCone39 base all
      [`OMA.S_oeis_a225551.RefugeBridge.ContactRefuge.interiorCapped,
       `OMA.S_oeis_a225551.RefugeBridge.centre_reserve_no_win]
    unless missing.isEmpty do
      throw <| IO.userError s!"Missing proof dependencies: {missing.toList}"
    IO.println s!"Replaying {selected.size} selected archived declarations through the kernel"
    base.replay selected
  setEnv next

recheck_kqk_archive_39

end OMA.S_oeis_a225551.SolLower39
