import Stretching.Blowup
import GeneralizedCLM.Blowup
open Lean

def isFoundation (m : Name) : Bool :=
  [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets,
   `ImportGraph, `LeanSearchClient, `CAS, `FloatLib, `Constants].any (·.isPrefixOf m)
def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]! | none => `_current
def uses (ci : ConstantInfo) : List Name :=
  ci.type.getUsedConstants.toList ++ (match ci with
    | .defnInfo d => d.value.getUsedConstants.toList | .thmInfo t => t.value.getUsedConstants.toList
    | .inductInfo i => i.ctors | _ => [])

/-- The Mathlib declarations in Fourier analysis, distributions and L^p that the project part of the
closure uses directly: what Mathlib provides and the other libraries may lack. -/
partial def mathFrontier (env : Environment) (roots : List Name) : NameSet × NameSet := Id.run do
  let mut seen : NameSet := {}; let mut front : NameSet := {}; let mut todo := roots
  while !todo.isEmpty do
    let c := todo.head!; todo := todo.tail!
    if seen.contains c then continue
    let some ci := env.find? c | continue
    let m := moduleOf env c
    if isFoundation m then
      if [`Mathlib.Analysis.Fourier, `Mathlib.Analysis.Distribution, `Mathlib.MeasureTheory.Function.LpSpace,
          `Mathlib.Analysis.SpecialFunctions.Gaussian, `Mathlib.MeasureTheory.Function.L2Space,
          `Mathlib.Analysis.InnerProductSpace.L2Space].any (·.isPrefixOf m) then front := front.insert c
      continue
    seen := seen.insert c
    todo := uses ci ++ todo
  return (seen, front)

def show1 (tag : String) (roots : List Name) : CoreM Unit := do
  let env ← getEnv
  let (_, f) := mathFrontier env roots
  let f := f.toList.filter (!·.isInternal)
  IO.println s!"## {tag}: {f.length} Mathlib Fourier/L^2/distribution declarations used directly"
  for n in (f.toArray.qsort (·.toString < ·.toString)).toList do IO.println s!"    {n} : {moduleOf env n}"

#eval show1 "Stretching.blowup" [`Stretching.blowup]
#eval show1 "GeneralizedCLM.blowup" [`GeneralizedCLM.blowup]
