import Lean
import NormScan

/-! A key for expressions that is the same for everything ring arithmetic makes equal.

Each variable, and each term that is no arithmetic, gets a pseudorandom value, and `+`, `*`, `-`, powers and numerals
are computed on the values modulo a prime. Two terms that are equal as polynomials always get the same value;
two that are not get the same one with negligible probability (Schwartz-Zippel). A function's key is computed from its
arguments' keys, so `f (x + y)` and `f (y + x)` agree too.

A key only suggests: subtraction on `ℕ` is a function like any other, but division is taken as `x * y⁻¹` with
`x * x⁻¹ = 1`, which needs `x ≠ 0`. Whatever a key proposes has to be checked by Lean. -/

open Lean Meta

namespace AlgebraKey

/-- 2 ^ 127 - 1, a prime. Values live modulo `prime`, exponents modulo `prime - 1`. -/
def prime : Nat := 170141183460469231731687303715884105727

def powMod (m a n : Nat) : Nat := Id.run do
  let mut (r, b, k) := (1 % m, a % m, n)
  while k != 0 do
    if k % 2 == 1 then r := r * b % m
    b := b * b % m
    k := k / 2
  return r

/-- A pseudorandom number below 2 ^ 128 from a tag and values. -/
def mix (tag : UInt64) (xs : Array Nat) : Nat := Id.run do
  let mut s : NormScan.Hash128 := ⟨0x9e37 + tag, 0x79b9 ^^^ tag⟩
  for x in xs do
    s := NormScan.mix128 s 1 (UInt64.ofNat (x % 18446744073709551616))
    s := NormScan.mix128 s 2 (UInt64.ofNat (x / 18446744073709551616))
  return s.h1.toNat * 18446744073709551616 + s.h2.toNat

def ofName (n : Name) : Nat :=
  let (h, _) := NormScan.hashName128 n {}
  h.h1.toNat * 18446744073709551616 + h.h2.toNat

/-- What arithmetic a type has. -/
structure Kind where
  semiring : Bool := false
  ring     : Bool := false
  field    : Bool := false
  linear   : Bool := false
  /-- `ℕ` or `ℤ`: `a < b` is `a + 1 ≤ b`. -/
  whole    : Bool := false
  isNat    : Bool := false

structure State where
  kinds  : ExprStructMap Kind := {}
  values : ExprStructMap Nat := {}
  exps   : ExprStructMap Nat := {}

abbrev M := StateRefT State MetaM

def has (cls : Name) (α : Expr) : MetaM Bool := do
  unless (← getEnv).contains cls do return false
  try
    let .sort u ← whnf (← inferType α) | return false
    let some v ← decLevel? u | return false
    return (← synthInstance? (mkApp (mkConst cls [v]) α)).isSome
  catch _ => return false

def kindOf (α : Expr) : M Kind := do
  if α.hasLooseBVars then return {}
  if let some k := (← get).kinds[ExprStructEq.mk α]? then return k
  let k : Kind ←
    if α.isConstOf ``Nat then pure { semiring := true, linear := true, whole := true, isNat := true }
    else if α.isConstOf ``Int then pure { semiring := true, ring := true, linear := true, whole := true }
    else if α.isSort || α.isForall then pure {}
    else do
      let ring ← has `CommRing α
      let semiring ← if ring then pure true else has `CommSemiring α
      if !semiring then pure {}
      else pure { semiring, ring, field := ← (if ring then has `Field α else pure false), linear := ← has `LinearOrder α }
  modify fun s => { s with kinds := s.kinds.insert (ExprStructEq.mk α) k }
  return k

def lit? (e : Expr) : Option Nat := match e with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

mutual

/-- The value of `e`, modulo `prime - 1` for an exponent and modulo `prime` otherwise. `env` holds the values of the
bound variables, innermost last. -/
partial def value (exp : Bool) (env : Array Nat) (e : Expr) : M Nat := do
  if !e.hasLooseBVars then
    let st ← get
    let cache := if exp then st.exps else st.values
    if let some v := cache[ExprStructEq.mk e]? then return v
  let m := if exp then prime - 1 else prime
  let v := (← value' exp m env e) % m
  if !e.hasLooseBVars then
    if exp then modify fun s => { s with exps := s.exps.insert (ExprStructEq.mk e) v }
    else modify fun s => { s with values := s.values.insert (ExprStructEq.mk e) v }
  return v

partial def value' (exp : Bool) (m : Nat) (env : Array Nat) (e : Expr) : M Nat := do
  let e := NormScan.rewriteNormApp e.consumeMData.headBeta
  let v := value exp env
  let other : M Nat := do
    -- Keys of parts are always taken modulo `prime`, so an atom is the same thing in an exponent.
    let k := value false env
    let bound := mix 90 #[env.size]
    match e with
    | .app f a =>
      if let .const n _ := a.getAppFn then
        if ← isInstance n then return mix 1 #[← k f, 0]
      return mix 1 #[← k f, ← k a]
    | .lam _ t b _ => return mix 2 #[← k t, ← value false (env.push bound) b]
    | .forallE _ t b _ => return mix 3 #[← k t, ← value false (env.push bound) b]
    | .letE _ t x b _ => return mix 5 #[← k t, ← k x, ← value false (env.push bound) b]
    | .proj s i b => return mix 6 #[ofName s, i, ← k b]
    | .const n _ => return ofName n
    | .fvar id => return mix 9 #[ofName id.name]
    | .mvar id => return mix 10 #[ofName id.name]
    | .lit (.natVal n) => return n
    | .lit l => return mix 11 #[(hash l).toNat]
    | .sort l => return mix 7 #[if l.isZero then 0 else 1]
    | .bvar i => return env[env.size - 1 - i]?.getD (mix 12 #[i])
    | _ => return mix 8 #[e.hash.toNat]
  if !e.isApp then
    return ← if e.isConstOf ``Nat.zero then pure 0 else other
  let args := e.getAppArgs
  let .const c _ := e.getAppFn | return ← other
  match c, args with
  | ``HAdd.hAdd, #[α, _, _, _, a, b] => if (← kindOf α).semiring then return (← v a) + (← v b) else other
  | ``HMul.hMul, #[α, _, _, _, a, b] => if (← kindOf α).semiring then return (← v a) * (← v b) else other
  | ``HSub.hSub, #[α, _, _, _, a, b] => if (← kindOf α).ring then return (← v a) + (m - (← v b)) else other
  | ``Neg.neg, #[α, _, a] => if (← kindOf α).ring then return m - (← v a) else other
  | ``Inv.inv, #[α, _, a] => if !exp && (← kindOf α).field then return powMod m (← v a) (m - 2) else other
  | ``HDiv.hDiv, #[α, _, _, _, a, b] =>
    if !exp && (← kindOf α).field then return (← v a) * powMod m (← v b) (m - 2) else other
  | ``HSMul.hSMul, #[α, β, _, _, a, b] =>
    if (α == β || α.isConstOf ``Nat || α.isConstOf ``Int) && (← kindOf β).semiring then return (← v a) * (← v b)
    else other
  | ``HPow.hPow, #[α, β, _, _, a, n] =>
    let kind ← kindOf α
    if !kind.semiring then other
    else if let some n := lit? n then return powMod m (← v a) n
    else if !exp && (β.isConstOf ``Nat || (β.isConstOf ``Int && kind.field)) then
      return powMod m (← v a) (← value true env n)
    else other
  | ``OfNat.ofNat, #[α, _, _] => match lit? e with
    | some n => if (← kindOf α).semiring then return n else other
    | none => other
  | ``Nat.succ, #[a] => return (← v a) + 1
  | ``Nat.cast, #[α, _, a] | ``Int.cast, #[α, _, a] | `Rat.cast, #[α, _, a] =>
    if (← kindOf α).semiring then v a else other
  | ``LE.le, #[α, _, a, b] => order env false false α a b other
  | ``LT.lt, #[α, _, a, b] => order env false true α a b other
  | ``Not, #[a] =>
    let a := NormScan.rewriteNormApp a.consumeMData
    match a.getAppFn, a.getAppArgs with
    | .const ``LE.le _, #[α, _, x, y] => order env true false α x y other
    | .const ``LT.lt _, #[α, _, x, y] => order env true true α x y other
    | _, _ => other
  | ``Eq, #[α, a, b] =>
    let kind ← kindOf α
    if kind.ring || kind.isNat then
      let d := ((← value false env a) + (prime - (← value false env b))) % prime
      return mix 22 #[min d (prime - d)]
    else other
  | _, _ => other

/-- `a ≤ b` is `0 ≤ b - a`; `¬ a ≤ b` is `b < a` in a linear order; and `a < b` is `a + 1 ≤ b` on whole numbers. -/
partial def order (env : Array Nat) (neg strict : Bool) (α a b : Expr) (other : M Nat) : M Nat := do
  let kind ← kindOf α
  unless (kind.ring || kind.isNat) && (!neg || kind.linear) do return ← other
  let (a, b, strict) := if neg then (b, a, !strict) else (a, b, strict)
  let d := ((← value false env b) + (prime - (← value false env a))) % prime
  if kind.whole then return mix 20 #[if strict then (d + prime - 1) % prime else d]
  return mix (if strict then 21 else 20) #[d]

end

/-- A goal as keys. -/
structure GoalKey where
  target : Nat
  /-- Whether the goal is a proposition. In a definition, a tactic that also closes the goal can change its value. -/
  prop   : Bool
  /-- Of the hypotheses together, whatever their order. -/
  hyps   : Nat
  /-- The target is an equation whose two sides are the same by arithmetic alone. -/
  identity : Bool
  /-- A hypothesis that says the same as the target. -/
  hyp?   : Option Name
  /-- Terms `e` for `linear_combination e`, the simplest first. -/
  combos : Array String := #[]

/-- The two sides of an equation in a commutative ring, and the ring. -/
def ringEq? (type : Expr) : M (Option (Expr × Nat)) := do
  let (``Eq, #[α, a, b]) := type.consumeMData.getAppFnArgs | return none
  unless (← kindOf α).ring do return none
  return some (α, ((← value false #[] a) + (prime - (← value false #[] b))) % prime)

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
`a - b = c * (x - y) + c' * (x' - y')` holds for the values too, so arithmetic on them finds the coefficients. -/
def combinations (target : Expr) : M (Array String) := do
  let some (α, d) ← ringEq? target | return #[]
  if d == 0 then return #[]
  let mut eqs : Array (Expr × Nat × Nat) := #[]
  let mut terms : ExprStructMap Unit × Array Expr := ← coefficients α target {} #[]
  for h in (← getLCtx).decls.toArray.reverse.filterMap id do
    if h.isImplementationDetail || h.userName.hasMacroScopes || eqs.size ≥ 12 then continue
    let type ← instantiateMVars h.type
    if let some (β, v) ← ringEq? type then
      if β == α && v != 0 then
        eqs := eqs.push (h.toExpr, v, powMod prime v (prime - 2))
        terms ← coefficients α type terms.1 terms.2
  if eqs.isEmpty then return #[]
  let field := (← kindOf α).field
  -- By value: how to write the coefficient, none for 1.
  let mut coefs : Array (Nat × String) := #[(1, ""), (prime - 1, "-"), (2, "2 * "), (prime - 2, "-2 * ")]
  if field then
    coefs := coefs ++ #[(powMod prime 2 (prime - 2), "1 / 2 * "), (prime - powMod prime 2 (prime - 2), "-1 / 2 * ")]
  for t in terms.2 do
    let v ← value false #[] t
    if v == 0 then continue
    let s := toString (← ppExpr t)
    if s.contains '✝' || s.contains '\n' || s.contains '⋯' || s.length > 60 then continue
    coefs := coefs ++ #[(v, s!"({s}) * "), (prime - v, s!"-({s}) * ")]
    if field then
      let i := powMod prime v (prime - 2)
      coefs := coefs ++ #[(i, s!"({s})⁻¹ * "), (prime - i, s!"-({s})⁻¹ * ")]
  let mut table : Std.HashMap Nat String := {}
  for (v, s) in coefs do
    if !table.contains v then table := table.insert v s
  let mut out : Array String := #[]
  for (h, _, inv) in eqs do
    if let some c := table[d * inv % prime]? then out := out.push s!"{c}{← ppExpr h}"
  if out.isEmpty then
    for i in [0:eqs.size] do
      let (h, v, _) := eqs[i]!
      for (c, s) in coefs do
        let rest := (d + (prime - c * v % prime)) % prime
        for j in [i+1:eqs.size] do
          let (h', _, inv) := eqs[j]!
          if let some c' := table[rest * inv % prime]? then
            out := out.push s!"{s}{← ppExpr h} + {c'}{← ppExpr h'}"
  return (out.qsort (·.length < ·.length)).extract 0 3

def goalKey (g : MVarId) : M GoalKey := g.withContext do
  let target ← instantiateMVars (← g.getType)
  let t ← value false #[] target
  let prop ← try isProp target catch _ => pure false
  let mut hyps := 0
  let mut hyp? : Option Name := none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let type ← instantiateMVars d.type
    let k ← value false #[] type
    if k == t && prop then hyp? := some d.userName
    let val ← match d.value? with
      | some x => value false #[] (← instantiateMVars x)
      | none => pure 0
    -- A hypothesis that `rw ... at h` replaces is a new variable with the same name.
    let id := if ← isProp type then ofName d.userName else ofName d.fvarId.name
    hyps := (hyps + mix 50 #[id, k, val]) % prime
  let identity ← match target.consumeMData.getAppFnArgs with
    | (``Eq, #[α, a, b]) => do
      let kind ← kindOf α
      if kind.semiring then pure ((← value false #[] a) == (← value false #[] b)) else pure false
    | _ => pure false
  let combos ← if identity || hyp?.isSome then pure #[] else combinations target
  return { target := t, prop, hyps, identity, hyp?, combos }

end AlgebraKey
