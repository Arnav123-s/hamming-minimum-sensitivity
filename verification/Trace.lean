-- SPDX-License-Identifier: Apache-2.0
import Hamming
import Lean

/-! Independent inventory in a normal Lean frontend, with extension data loaded.
Start from each local kernel declaration, including internal definitions. -/

open Lean

namespace ProofAudit

def refs (c : ConstantInfo) : IO (Array Name) := do
  let a ← IO.mkRef ({} : NameSet)
  let collect := fun (t : Expr) => t.forEach fun e => do
    match e with
    | .const n _ | .proj n _ _ => a.modify (fun s => s.insert n)
    | _ => pure ()
  collect c.type
  match c with
  | .thmInfo t => collect t.value
  | .opaqueInfo t => collect t.value
  | .defnInfo t => collect t.value
  | .ctorInfo t => a.modify (fun s => s.insert t.induct)
  | .inductInfo t =>
    for n in t.all ++ t.ctors do a.modify (fun s => s.insert n)
  | .recInfo t =>
    for n in t.all do a.modify (fun s => s.insert n)
    for r in t.rules do
      a.modify (fun s => s.insert r.ctor)
      collect r.rhs
  | _ => pure ()
  return (← a.get).toList.toArray

def nameJson (nm : Name) : Json :=
  let rec parts : Name → List Json → List Json
    | .anonymous, a => a
    | .str p s, a => parts p (.str s :: a)
    | .num p n, a => parts p (toJson n :: a)
  .arr (parts nm []).toArray

def inspect (env : Environment) : IO Unit := do
  unless Compiler.getImplementedBy? env ``Array.modifyM == some `Array.modifyMUnsafe do
    throw (IO.userError "missing implementation-attribute control")
  -- Include the entire family of recursors that external readers receive.
  let mut elim : NameMap (Array Name) := {}
  for (_, info) in env.constants do
    if let .recInfo r := info then
      for owner in r.all do
        elim := elim.insert owner (((elim.find? owner).getD #[]).push r.name)
  let mut queue := #[]
  let mut locals := 0
  let mut helpers := 0
  for m in env.header.moduleNames do
    if m.getRoot == `Hamming then
      let some i := env.getModuleIdx? m | throw (IO.userError s!"module absent {m}")
      IO.println s!"PROJECT {m}"
      for c in env.header.moduleData[i]!.constants do
        if c.isUnsafe || c.isPartial then
          IO.println s!"HELPER {m} {c.name} {c.isUnsafe} {c.isPartial}"
          helpers := helpers + 1
        else
          queue := queue.push (c.name,c.name)
          locals := locals + 1
  if locals == 0 then throw (IO.userError "no local roots")
  let mut seen : Std.HashSet Name := {}
  let mut bad := 0
  let mut used : NameSet := {}
  while !queue.isEmpty do
    let layer := queue
    queue := #[]
    for (name, parent) in layer do
      if seen.contains name then continue
      seen := seen.insert name
      let some c := env.find? name | throw (IO.userError s!"missing dependency {name}")
      IO.println s!"NODE {(nameJson name).compress}"
      let imp := Compiler.getImplementedBy? env name
      let ax := match c with
        | .axiomInfo _ => true
        | _ => false
      if ax then used := used.insert name
      if c.isUnsafe || c.isPartial || imp.isSome ||
          (ax && !["propext", "Classical.choice", "Quot.sound"].contains name.toString) ||
          ["Lean.ofReduce", "Lean.trustCompiler", "sorryAx", "native_decide"].any
            (fun s => name.toString.startsWith s) then
        IO.println s!"FORBIDDEN {name} via {parent} unsafe={c.isUnsafe} partial={c.isPartial} impl={imp} axiom={ax}"
        bad := bad + 1
      for child in (← refs c) ++ ((elim.find? name).getD #[]) do
        if !seen.contains child then queue := queue.push (child,name)
  IO.println s!"GRAPH roots={locals} helpers={helpers} declarations={seen.size} forbidden={bad} axioms={used.toList}"
  if helpers != 0 then throw (IO.userError "unexpected nonlogical helper")
  if bad != 0 then throw (IO.userError "proof graph rejected")

end ProofAudit

set_option maxHeartbeats 0 in
run_cmd do
  ProofAudit.inspect (← getEnv)
