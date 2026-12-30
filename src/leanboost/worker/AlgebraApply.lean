import Lean
import AlgebraKey

/-! Whether a theorem with the algebra key of a statement proves it. The key gives each variable and hypothesis a name
after its part, so those with the same name in both say how to apply the theorem. -/

open Lean Meta Elab

namespace AlgebraKey

/-- `s` with `0 < x → …` for names that cannot be written, and the goal after introducing everything. -/
def introAll (g : MVarId) (s : Statement) : MetaM (Array Name × MVarId) := do
  let mut names : Array Name := #[]
  let mut type := (← g.getType).consumeMData
  for i in [0:s.types.size] do
    let .forallE n _ b _ := type | break
    let fresh := (if s.isVar[i]! then "x" else "h")
    let usable := !n.isAnonymous && !n.hasMacroScopes && !names.contains n
    let mut name := n
    if s.infos[i]! == .instImplicit then name ← mkFreshUserName `inst
    else if !usable then
      let mut k := 1
      while names.contains (.mkSimple s!"{fresh}{k}") do k := k + 1
      name := .mkSimple s!"{fresh}{k}"
    names := names.push name
    type := b.consumeMData
  let (_, g) ← g.introN names.size names.toList
  return (names, g)

/-- A tactic for what differs by the order of sums, products and equations only, without Mathlib too. -/
def reorder (env : Environment) : String :=
  if env.contains `mul_comm then "simpa only [mul_comm, add_comm, eq_comm] using "
  else "simpa only [Nat.mul_comm, Nat.add_comm, Int.mul_comm, Int.add_comm, eq_comm] using "

/-- `thm x y h` for the statement `s`, whose variables and hypotheses are `names`: with the hypotheses as they are,
then, if there are any, with each proved from those there. Last, the same with the types named, where nothing else shows
them. -/
def applications (thm : Name) (type : Expr) (t s : Statement) (names : Array Name) (reorder : String) :
    Array String := Id.run do
  let mut binders : Array Name := #[]
  let mut type := type.consumeMData
  repeat
    let .forallE n _ b _ := type | break
    binders := binders.push n
    type := b.consumeMData
  let mut used : Array Nat := #[]
  -- How to prove a hypothesis that is not there as `thm` has it, and what that makes of the application.
  let mut ways := #["", "linarith", "omega", reorder].map (·, toString thm)
  let mut typed := ways
  let mut hyps := false
  for i in [0:t.types.size] do
    if t.infos[i]! == .instImplicit then continue
    -- The type of a general lemma is found by Lean.
    let isVar := t.isVar[i]! || t.hidden[i]!
    let j? := (List.range s.types.size).find? fun j => !t.hidden[i]! && !used.contains j &&
      s.isVar[j]! == t.isVar[i]! && s.infos[j]! != .instImplicit &&
      (if t.isVar[i]! then s.name j == t.name i else s.parts[j]! == t.parts[i]!)
    if let some j := j? then used := used.push j
    let arg := (j?.map fun j => toString names[j]!).getD "_"
    if t.infos[i]! == .default then
      if !isVar then hyps := true
      let add := fun ((tactic, app) : String × String) => (tactic,
        if isVar || tactic == "" then s!"{app} {arg}"
        else if tactic.endsWith " " then s!"{app} (by {tactic}{arg})"
        else s!"{app} (by {tactic})")
      ways := ways.map add
      typed := typed.map add
    else if j?.isSome then
      let n := binders[i]!
      unless n.isAnonymous || n.hasMacroScopes do
        let add := fun ((tactic, app) : String × String) => (tactic, s!"{app} ({n} := {arg})")
        typed := typed.map add
        if !t.types[i]!.isSort then ways := ways.map add
  let shown := fun (as : Array (String × String)) => if hyps then as.map (·.2) else #[as[0]!.2]
  return shown ways ++ if typed == ways then #[] else shown typed

/-- Whether `tactic` proves the goal `g`, which `root` of type `type` comes down to, and the kernel accepts it. -/
def proves (levels : List Name) (type root : Expr) (g : MVarId) (tactic : String) : TermElabM Bool := do
  let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"({tactic})" | return false
  let saved ← saveState
  let ok ← tryCatchRuntimeEx (do
      Core.resetMessageLog
      let rest ← withCurrHeartbeats <| withTheReader Core.Context ({ · with maxHeartbeats := 40000000 }) <|
        Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic stx))
      Term.synthesizeSyntheticMVarsNoPostponing
      let value ← instantiateMVars root
      if !rest.isEmpty || value.hasMVar || value.hasSorry || (← Core.getMessageLog).hasErrors then pure false
      else
        addDecl (.thmDecl { name := `leanboostLookupCheck, levelParams := levels, type, value })
        pure true)
    fun _ => pure false
  saved.restore
  return ok

/-- The first tactic that proves the statement from `apps`, the ways to apply a theorem. -/
def proof? (levels : List Name) (type root : Expr) (g : MVarId) (apps : Array String) : TermElabM (Option String) := do
  let proves := proves levels type root g
  for app in apps do
    -- Before the rest: here the goal says what the implicit arguments are.
    if ← proves s!"exact {app}" then return s!"exact {app}"
    let saved ← saveState
    -- Terms for `linear_combination`, if Lean accepts `app` at all.
    let combos? ← tryCatchRuntimeEx (do
        let .ok stx := Parser.runParserCategory (← getEnv) `tactic s!"have := {app}" | pure none
        let [g] ← Tactic.run g (Tactic.withoutRecover (Tactic.evalTactic stx)) | pure none
        if (← Core.getMessageLog).hasErrors then pure none
        else g.withContext do
          return some ((← (combinations (← instantiateMVars (← g.getType))).run' {}).filter (·.endsWith "this")))
      fun _ => pure none
    saved.restore
    let some combos := combos? | continue
    let combos := combos.map fun c => if c == "this" then app else s!"{c.dropEnd 4}({app})"
    for s in combos.map (s!"linear_combination {·}") ++ #[s!"linarith [{app}]",
        s!"exact_mod_cast {app}", s!"have := {app}; omega", s!"convert {app} using 2 <;> ring",
        s!"{reorder (← getEnv)}{app}", s!"convert {app} using 5 <;> ring",
        s!"have := {app}; ring_nf at this ⊢; exact this"] ++
        combos.map (s!"linear_combination (norm := ring_nf) {·}") ++
        #[s!"have := {app}; ring_nf at this ⊢; linarith"] do
      if ← proves s then return s
    return none
  return none

/-- `type` as the case of a more general lemma, once for each type of numbers in it, and as such a lemma itself. -/
def generalStatements (type : Expr) : MetaM (Array Statement) := do
  let mut out := #[]
  for t in numbers do
    if (type.find? (·.isConstOf t)).isSome then
      -- Those of `R` show by their names, but not all of `ℝ` do.
      let cache ← IO.mkRef ({ fuel := 400, steps := 50000 } : State)
      let instances ← instanceNames type
      let oracle := { byName with
        type := t
        isInst := fun e x => return (← byName.isInst e x) || x.getAppFn.constName?.any instances.contains }
      if let .ok s := ← (statement {} type oracle cache).toBaseIO then out := out.push s
  if let some s := ← ofGeneral type (← IO.mkRef {}) then out := out.push s
  return out
where
  numbers := [``Nat, ``Int, `Rat, `Real, `Complex]
  instanceNames (type : Expr) : MetaM NameSet := type.getUsedConstants.foldlM (init := {}) fun s n => do
    return if (← isInstance n) && numbers.contains n.getPrefix then s.insert n else s

/-- What the statement `type` gets from each of the theorems `candidates`, which have its key. -/
def checkCandidates (levels : List Name) (type : Expr) (candidates : Array String) : TermElabM Json := do
  let cache ← IO.mkRef ({} : State)
  let some s ← ofTheorem type cache | return .null
  let generals ← generalStatements type
  let root ← mkFreshExprSyntheticOpaqueMVar type
  let (names, g) ← introAll root.mvarId! s
  let start ← IO.monoMsNow
  let answer (status : String) (proof : Option String := none) (thm : Option String := none) : Json := Json.mkObj <|
    (thm.map fun n => ("decl_name", Json.str n)).toList ++ [("status", Json.str status)] ++
      (proof.map fun p => ("proof", Json.str p)).toList
  let mut out := #[]
  -- No theorem is needed for what arithmetic alone proves.
  let alone := if s.trivial then ["ring", "push_cast; ring", "omega", "rfl", "field_simp", "field_simp; ring"]
    else ["linarith", "omega"]
  for tactic in alone do
    if ← proves levels type root g tactic then
      out := out.push (answer "proves" tactic)
      break
  for c in candidates do
    let name := c.toName
    let status ← do
      let some info := (← getEnv).find? name | pure (answer "not imported" none c)
      if (← IO.monoMsNow) - start > 15000 then pure (answer "not checked" none c)
      else
        let some t ← ofTheorem info.type cache | pure (answer "not checked" none c)
        -- As a general lemma, if it says the same only so.
        let (t, s) ← if t.key == s.key then pure (t, s) else do
          let some t' ← ofGeneral info.type cache | pure (t, s)
          pure <| (generals.find? (·.key == t'.key)).elim (t, s) (t', ·)
        let p ← proof? levels type root g (applications name info.type t s names (reorder (← getEnv)))
        pure (answer (if p.isSome then "proves" else "not proved") p c)
    out := out.push status
  let shown := (Array.range names.size).filter fun i => s.infos[i]! != .instImplicit
  return Json.mkObj [("intro", toJson (shown.map fun i => toString names[i]!)), ("checked", .arr out)]

end AlgebraKey
