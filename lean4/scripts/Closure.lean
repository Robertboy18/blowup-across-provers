import Stretching.Blowup
import GeneralizedCLM.Blowup
open Lean Meta

/-- Modules whose declarations count as library foundations, not port work. -/
def isFoundation (m : Name) : Bool :=
  [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
   `ImportGraph, `LeanSearchClient, `CAS, `FloatLib, `Constants].any (·.isPrefixOf m)

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => `_current

/-- Transitive closure over types and values, stopping at foundation modules. With `typesOnly`
only types and definition bodies are followed (what the statements mean, not the proofs). -/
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
    | .opaqueInfo o => used := used ++ o.value.getUsedConstants.toList
    | .inductInfo i => used := used ++ i.ctors
    | .ctorInfo c' => used := used ++ [c'.induct]
    | _ => pure ()
    todo := used ++ todo
  return seen

def report (tag : String) (roots : List Name) (typesOnly : Bool) : CoreM Unit := do
  let env ← getEnv
  let s := depClosure env roots typesOnly
  let names := s.toList.filter (fun n => !n.isInternal)
  let mut byMod : Std.HashMap Name Nat := {}
  for n in names do byMod := byMod.insert (moduleOf env n) (byMod.getD (moduleOf env n) 0 + 1)
  IO.println s!"## {tag}: {names.length} declarations (non-internal) in {byMod.size} modules"
  let pkgs := byMod.toList.foldl (fun (acc : Std.HashMap Name Nat) (m, k) =>
    acc.insert m.getRoot (acc.getD m.getRoot 0 + k)) {}
  for (p, k) in pkgs.toList do IO.println s!"  package {p}: {k}"
  for (m, k) in (byMod.toList.toArray.qsort (fun a b => a.2 > b.2)).toList do IO.println s!"  {k} {m}"
  if typesOnly then
    for n in (names.toArray.qsort (·.toString < ·.toString)).toList do
      IO.println s!"    {n} : {moduleOf env n}"

#eval report "Stretching.blowup, full proof" [`Stretching.blowup] false
#eval report "GeneralizedCLM.blowup, full proof" [`GeneralizedCLM.blowup] false
#eval report "both, full proof" [`Stretching.blowup, `GeneralizedCLM.blowup] false
#eval report "both, statements and definitions only" [`Stretching.blowup, `GeneralizedCLM.blowup] true
#print axioms Stretching.blowup
#print axioms GeneralizedCLM.blowup
