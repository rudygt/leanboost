import Lean

/- A check for one pair returned by the LeanBoost statement index.
   Import the modules containing the declarations before using the command.
   This checks direct proof reuse, in the given universe order, in both directions.
   Each kernel extension is discarded. No declaration is added to the active file. -/

open Lean Elab Command

namespace LeanBoost.Rulebook

def checkDirection (env : Environment) (src tgt : Name) : CommandElabM Unit := do
  let some (.thmInfo a) := env.find? src | throwError "expected a theorem: {src}"
  let some (.thmInfo b) := env.find? tgt | throwError "expected a theorem: {tgt}"
  unless a.levelParams.length == b.levelParams.length do
    throwError "different universe counts"
  let lvls := a.levelParams.map Level.param
  let decl := Declaration.thmDecl {
    name := `LeanBoost.Rulebook.pairWitness
    type := b.type.instantiateLevelParams b.levelParams lvls
    value := mkConst src lvls
    levelParams := a.levelParams
  }
  match env.toKernelEnv.addDeclCore 2000000 4096 decl none with
  | .ok _ => logInfo m!"accepted {src} as {tgt}"
  | .error _ => throwError "could not verify {src} as {tgt} within the kernel limits"

elab "#check_pair " a:ident " and " b:ident : command => do
  let env ← getEnv
  let x ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo a
  let y ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo b
  if x == y then throwError "expected two distinct theorems"
  checkDirection env x y
  checkDirection env y x

end LeanBoost.Rulebook
