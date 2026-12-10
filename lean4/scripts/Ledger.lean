import Stretching.Blowup
import GeneralizedCLM.Blowup
open Lean Meta

/-- Library foundations (Mathlib and below) and the proof tactics' own code (SymLean's CAS, FloatLib):
neither is port work, since a port proves the same algebra with its own tactics. -/
def isFoundation (m : Name) : Bool :=
  [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
   `ImportGraph, `LeanSearchClient, `CAS, `FloatLib, `Constants].any (·.isPrefixOf m)

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

def kindOf : ConstantInfo → String
  | .defnInfo _ => "definition" | .thmInfo _ => "theorem" | .inductInfo _ => "structure"
  | .ctorInfo _ => "constructor" | .opaqueInfo _ => "definition" | .axiomInfo _ => "axiom"
  | _ => "other"

/-- Direct project uses of a declaration: constants outside the foundations, with auxiliary and
projection names mapped back to the declaration they belong to. -/
def directUses (env : Environment) (ci : ConstantInfo) : List Name :=
  let raw := ci.type.getUsedConstants.toList ++ (match ci with
    | .defnInfo d => d.value.getUsedConstants.toList
    | .thmInfo t => t.value.getUsedConstants.toList
    | .inductInfo i => i.ctors | _ => [])
  let clean := raw.filterMap fun n =>
    let n := if n.isInternal then (n.eraseMacroScopes.getPrefix) else n
    let n := match env.getProjectionStructureName? n with | some s => s | none => n
    let n := match env.find? n with | some (.ctorInfo c) => c.induct | _ => n
    if isFoundation (moduleOf env n) || n == ci.name || n.isInternal then none else some n
  clean.eraseDups

partial def depClosure (env : Environment) (roots : List Name) (typesOnly : Bool) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := roots
  while !todo.isEmpty do
    let c := todo.head!; todo := todo.tail!
    if seen.contains c then continue
    let some ci := env.find? c | continue
    if isFoundation (moduleOf env c) then continue
    seen := seen.insert c
    let mut used := ci.type.getUsedConstants.toList
    match ci with
    | .defnInfo d => used := used ++ d.value.getUsedConstants.toList
    | .thmInfo t => if !typesOnly then used := used ++ t.value.getUsedConstants.toList
    | .inductInfo i => used := used ++ i.ctors
    | _ => pure ()
    todo := used ++ todo
  return seen

def isZoo (m : Name) : Bool := [`Stretching, `GeneralizedCLM].any (·.isPrefixOf m)

def dump : MetaM Unit := do
  let env ← getEnv
  -- BlowupZoo declarations of the two levels, then every outside declaration they use directly.
  let zoo := env.constants.toList.filterMap fun (n, ci) =>
    if isZoo (moduleOf env n) && !n.isInternal && kindOf ci != "constructor" && !isAuxRecursor env n
      && !(`_private).isPrefixOf n then some ci else none
  let mut out : Array Json := #[]
  let mut extra : NameSet := {}
  for ci in zoo do
    for u in directUses env ci do if !isZoo (moduleOf env u) then extra := extra.insert u
  -- Also: every definition the two statements mean, and the whole Lean route of level 3.
  for n in (depClosure env [`Stretching.blowup, `GeneralizedCLM.blowup] true).toList ++
      (depClosure env [`Stretching.blowup] false).toList do
    if !n.isInternal && !isZoo (moduleOf env n) then
      match env.find? n with
      | some (.ctorInfo _) => pure ()
      | some _ => extra := extra.insert n
      | none => pure ()
  let items := zoo ++ extra.toList.filterMap env.find?
  for ci in items do
    let ty ← ppExpr ci.type
    out := out.push <| Json.mkObj [
      ("id", toJson ci.name.toString), ("kind", toJson (kindOf ci)),
      ("module", toJson (moduleOf env ci.name).toString),
      ("statement", toJson s!"{ci.name} : {ty}"),
      ("depends_on", toJson ((directUses env ci).map (·.toString)))]
  IO.FS.writeFile "ledger-items.json" (Json.arr out).pretty

#eval dump
