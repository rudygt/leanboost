import Lean
import AlgebraValue

/-! The algebra keys of a goal: what `AlgebraValue.lean` computes, with Lean's elaborator to say what is a ring. -/

open Lean Meta

namespace AlgebraKey

def has (cls : Name) (α : Expr) : MetaM Bool := do
  unless (← getEnv).contains cls do return false
  try
    let .sort u ← whnf (← inferType α) | return false
    let some v ← decLevel? u | return false
    return (← synthInstance? (mkApp (mkConst cls [v]) α)).isSome
  catch _ => return false

def kindInContext (α : Expr) : MetaM Kind := do
  if α.isConstOf ``Nat || α.isConstOf ``Int then return ← byName.kind α
  if α.isSort || α.isForall then return {}
  let ring ← has `CommRing α
  let semiring ← if ring then pure true else has `CommSemiring α
  if !semiring then return {}
  return { semiring, ring, field := ← (if ring then has `Field α else pure false), linear := ← has `LinearOrder α }

abbrev M := StateRefT State MetaM

instance : MonadLift KeyM M where
  monadLift x := fun ref ctx st cctx cst =>
    let oracle : Oracle := {
      kind := fun α => kindInContext α ctx st cctx cst
      isInst := fun _ e => match e.getAppFn with
        | .const n _ => isInstance n cctx cst
        | _ => pure false }
    x oracle ref

/-- A goal as keys. -/
structure GoalKey where
  target : Nat
  /-- Whether the goal is a proposition. In a definition, a tactic that also closes the goal can change its value. -/
  prop   : Bool
  /-- Of the hypotheses together, whatever their order. -/
  hyps   : Nat
  /-- The target is an equation whose two sides are the same by arithmetic alone. -/
  identity : Bool
  /-- A hypothesis that says the same as the target, for an equation up to a factor. -/
  hyp?   : Option Name
  /-- Terms `e` for `linear_combination e`, the simplest first. -/
  combos : Array String := #[]

/-- The two sides of an equation in a commutative ring, and the ring. -/
def ringEq? (type : Expr) : M (Option (Expr × Vals)) := do
  let (``Eq, #[α, a, b]) := type.consumeMData.getAppFnArgs | return none
  unless (← kindOf {} α).ring do return none
  return some (α, .sub prime (← value false {} a) (← value false {} b))

/-- Subterms of `e` of type `α`, without bound variables, that can be coefficients. -/
partial def coefficients (α : Expr) (e : Expr) (seen : ExprStructMap Unit) (out : Array Expr) :
    MetaM (ExprStructMap Unit × Array Expr) := do
  if out.size ≥ 60 || seen.contains (ExprStructEq.mk e) then return (seen, out)
  let mut seen := seen.insert (ExprStructEq.mk e) ()
  let mut out := out
  if e.isApp || e.isFVar then
    unless e.hasLooseBVars || (lit? e).isSome do
      if ← (try return (← inferType e) == α catch _ => return false) then out := out.push e
  for a in e.getAppArgs do
    if a.isApp || a.isFVar then (seen, out) ← coefficients α a seen out
  return (seen, out)

/-- Ways to write the target equation as a combination of one or two hypotheses, each times a small coefficient:
`a - b = c * (x - y) + c' * (x' - y')` holds for the values too, so arithmetic on them finds the coefficients: those
that fit at one point are looked up, and then have to fit at all. -/
def combinations (target : Expr) : M (Array String) := do
  let some (α, d) ← ringEq? target | return #[]
  if d.isZero then return #[]
  let mut eqs : Array (Expr × Vals) := #[]
  let mut terms : ExprStructMap Unit × Array Expr := ← coefficients α target {} #[]
  for h in (← getLCtx).decls.toArray.reverse.filterMap id do
    if h.isImplementationDetail || h.userName.hasMacroScopes || eqs.size ≥ 12 then continue
    let type ← instantiateMVars h.type
    if let some (β, v) ← ringEq? type then
      if β == α && !v.isZero then
        eqs := eqs.push (h.toExpr, v)
        terms ← coefficients α type terms.1 terms.2
  if eqs.isEmpty then return #[]
  let field := (← kindOf {} α).field
  -- How to write the coefficient, nothing for 1.
  let half := Vals.inv (.const 2)
  let mut coefs : Array (Vals × String) :=
    #[(.const 1, ""), (.const (prime - 1), "-"), (.const 2, "2 * "), (.const (prime - 2), "-2 * ")]
  if field then coefs := coefs ++ #[(half, "1 / 2 * "), (.neg prime half, "-1 / 2 * ")]
  for t in terms.2 do
    let v ← value false {} t
    if v.isZero then continue
    let s := toString (← ppExpr t)
    if s.contains '✝' || s.contains '\n' || s.contains '⋯' || s.length > 60 then continue
    coefs := coefs ++ #[(v, s!"({s}) * "), (.neg prime v, s!"-({s}) * ")]
    if field then
      let i := Vals.inv v
      coefs := coefs ++ #[(i, s!"({s})⁻¹ * "), (.neg prime i, s!"-({s})⁻¹ * ")]
  -- A point where nothing to divide by is 0, if there is one.
  let at_ := ((List.range points).find? fun j => d[j]! != 0 && eqs.all (·.2[j]! != 0)).getD 0
  let invs := eqs.map fun (_, v) => powMod prime v[at_]! (prime - 2)
  let mut table : Std.HashMap Nat (Array (Vals × String)) := {}
  for (v, s) in coefs do
    let same := table.getD v[at_]! #[]
    if !same.any (·.1 == v) then table := table.insert v[at_]! (same.push (v, s))
  /- The coefficient `c` with `c * v = d`. -/
  let solve (d v : Vals) (inv : Nat) : Option String :=
    (table.getD (d[at_]! * inv % prime) #[]).findSome? fun (c, s) => if .mul prime c v == d then some s else none
  let mut out : Array String := #[]
  for (h, v) in eqs, inv in invs do
    if let some c := solve d v inv then out := out.push s!"{c}{← ppExpr h}"
  if out.isEmpty then
    for i in [0:eqs.size] do
      let (h, v) := eqs[i]!
      for (c, s) in coefs do
        let rest := (d[at_]! + (prime - c[at_]! * v[at_]! % prime)) % prime
        for j in [i+1:eqs.size] do
          if !table.contains (rest * invs[j]! % prime) then continue
          let (h', v') := eqs[j]!
          let rest := Vals.sub prime d (.mul prime c v)
          if rest.isZero then continue
          if let some c' := solve rest v' invs[j]! then
            out := out.push s!"{s}{← ppExpr h} + {c'}{← ppExpr h'}"
  return (out.qsort (·.length < ·.length)).extract 0 3

def goalKey (g : MVarId) : M GoalKey := g.withContext do
  modify fun s => { s with fuel := 4000, inEnv := {}, envs := 0 }
  let target ← instantiateMVars (← g.getType)
  let t ← value false {} target
  let prop ← try isProp target catch _ => pure false
  let mut hyps := 0
  let mut hyp? : Option Name := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    let k ← value false {} type
    if k == t && prop then hyp? := some d.userName
    let val ← match d.value? with
      | some x => value false {} (← instantiateMVars x)
      | none => pure #[]
    -- A hypothesis that `rw ... at h` replaces is a new variable with the same name.
    let id := if ← isProp type then ofName d.userName else ofName d.fvarId.name
    hyps := (hyps + digest 50 (#[id] ++ k ++ val)) % 340282366920938463463374607431768211456
  let identity ← match target.consumeMData.getAppFnArgs with
    | (``Eq, #[α, a, b]) => do
      let kind ← kindOf {} α
      if kind.semiring then pure ((← value false {} a) == (← value false {} b)) else pure false
    | _ => pure false
  let mut combos ← if identity then pure #[] else combinations target
  -- Not when it is a hypothesis as it stands; for a multiple of one, `linarith` may not do, as in `ZMod 3`.
  if let some h := hyp? then
    if combos.any fun c => c == toString h || c == s!"-{h}" then combos := #[]
  return { target := digest 51 t, prop, hyps, identity, hyp?, combos }

end AlgebraKey
