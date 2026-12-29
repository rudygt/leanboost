/-
Copyright (c) 2023 Scott Morrison. All rights reserved.
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Morrison

Adapted for leanboost from leanprover-community/repl v4.37.0,
REPL/Lean/InfoTree.lean and REPL/Snapshots.lean. Only the original tactic
traversal, goal display and in-memory tactic execution are needed here.
-/
import Lean

open Lean Elab Meta

namespace LeanBoostSession

/-- Ignore synthetic nodes and syntax that just groups or sequences tactics. -/
private def isTacticStep (stx : Syntax) : Bool :=
  match stx with
  | .node _ kind _ =>
    (stx.getHeadInfo matches .original ..) &&
    ![`null, ``cdot, ``cdotTk, ``Lean.Parser.Term.byTactic, ``Lean.Parser.Tactic.tacticSeq,
      ``Lean.Parser.Tactic.tacticSeq1Indented, ``Lean.Parser.Tactic.«tactic_<;>_»,
      ``Lean.Parser.Tactic.paren].contains kind
  | _ => false

/-- Preserve the REPL's preorder so that overlapping tactics resolve to the same step. -/
partial def tacticNodes (tree : InfoTree) (ctx? : Option ContextInfo := none) :
    List (TacticInfo × ContextInfo) :=
  match tree with
  | .context ctx t => tacticNodes t (ctx.mergeIntoOuter? ctx?)
  | .node info children =>
    let rest := children.toList.flatMap (tacticNodes · ctx?)
    match info, ctx? with
    | .ofTacticInfo i, some ctx => if isTacticStep i.stx then (i, ctx) :: rest else rest
    | _, _ => rest
  | .hole _ => []

def tacticRange (info : TacticInfo) (ctx : ContextInfo) : Position × Position :=
  let pos := info.stx.getPos?.getD 0
  (ctx.fileMap.toPosition pos, ctx.fileMap.toPosition (info.stx.getTailPos?.getD pos))

def ppTactic (info : TacticInfo) (ctx : ContextInfo) : IO Format :=
  ctx.runMetaM {} try
    PrettyPrinter.ppTactic ⟨info.stx⟩
  catch _ =>
    pure "<failed to pretty print>"

def ppGoalsAt (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId) : IO (List Format) :=
  ctx.runMetaM {} <| withMCtx mctx <| goals.mapM Meta.ppGoal

/-- Each tactic trial starts with the same snapshot. Its roots are the goals
open at the selected step, including when that step is inside a subproof. -/
structure ProofSnapshot where
  coreState   : Core.State
  coreContext : Core.Context
  metaState   : Meta.State
  metaContext : Meta.Context
  tacticState : Tactic.State
  rootGoals   : List MVarId

namespace ProofSnapshot

/-- Add the constants that `goals` mention and only `envAfter` has: the lemmas Lean made of the proofs inside earlier
steps, as `foo._proof_1` of the `by omega` in `w[i]'(by omega)`. The kernel does not know them otherwise. -/
partial def addAuxiliaries (envAfter : Environment) (goals : List MVarId) : MetaM Unit := do
  for g in goals do
    g.withContext do
      visit (← instantiateMVars (← g.getType))
      for d in ← getLCtx do
        visit (← instantiateMVars d.type)
        if let some v := d.value? (allowNondep := true) then visit (← instantiateMVars v)
where
  visit (e : Expr) : MetaM Unit := do
    for c in e.getUsedConstants do
      if (← getEnv).contains c then continue
      let some info := envAfter.find? c | continue
      let decl? := match info with
        | .thmInfo v => some (Declaration.thmDecl v)
        | .defnInfo v => some (Declaration.defnDecl v)
        | _ => none
      let some decl := decl? | continue
      visit info.type
      if let some v := info.value? (allowOpaque := true) then visit v
      try addDecl decl catch _ => pure ()

def create (ctx : ContextInfo) (envBefore envAfter : Environment) (info : TacticInfo) : IO ProofSnapshot := do
  let ctx := { ctx with mctx := info.mctxBefore, ngen := ctx.ngen.mkChild.1 }
  ctx.runMetaM {} do
    setEnv envBefore
    addAuxiliaries envAfter info.goalsBefore
    return {
      coreState := ← getThe Core.State
      coreContext := ← readThe Core.Context
      metaState := ← getThe Meta.State
      metaContext := ← readThe Meta.Context
      tacticState := { goals := info.goalsBefore }
      rootGoals := info.goalsBefore
    }

def newMessages (p before : ProofSnapshot) : List Message :=
  p.coreState.messages.toList.drop before.coreState.messages.toList.length

def runMetaM (p : ProofSnapshot) (t : MetaM α) : IO (α × ProofSnapshot) := do
  let ((a, metaState), coreState) ←
    (Meta.MetaM.run t p.metaContext p.metaState).toIO p.coreContext p.coreState
  return (a, { p with metaState, coreState })

/-- Run one candidate, resolving postponed terms before inspecting the final goals. -/
def runTacticM (p : ProofSnapshot) (t : Tactic.TacticM α) : IO (α × ProofSnapshot) := do
  let (((a, tacticState), _), p') ← p.runMetaM <| Term.TermElabM.run do
    let r ← (t { elaborator := .anonymous }).run p.tacticState
    Term.synthesizeSyntheticMVarsNoPostponing
    pure r
  return (a, { p' with tacticState })

def ppGoals (p : ProofSnapshot) : IO (List Format) :=
  Prod.fst <$> p.runMetaM (p.tacticState.goals.mapM Meta.ppGoal)

end ProofSnapshot
end LeanBoostSession
