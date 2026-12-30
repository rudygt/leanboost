import Lean
import NormScan

/-! A key for expressions that is the same for everything ring arithmetic makes equal.

Each variable, and each term that is no arithmetic, gets pseudorandom values at a few points, and `+`, `*`, `-`, powers
and numerals are computed on the values modulo a prime. Two terms that are equal as polynomials always get the same
values; two that are not get the same ones with negligible probability (Schwartz-Zippel), but for `(-1) ^ n`: it is 1 or
-1 at each point, so it looks like 1 at all of them once in `2 ^ points` times. A function's key is computed from its
arguments' keys, so `f (x + y)` and `f (y + x)` agree too. So do equations when one is a multiple of the other, and
statements whose variables and hypotheses come in another order (`statement`).

A key only suggests: subtraction on `ℕ` is a function like any other, but division is taken as `x * y⁻¹` with
`x * x⁻¹ = 1`, which needs `x ≠ 0`, and `2 * a = 2 * b` says less than `a = b` in some rings. Whatever a key proposes
has to be checked by Lean. -/

open Lean Meta

namespace AlgebraKey

/-- Values live modulo this prime below 2 ^ 61, exponents modulo `prime - 1`. `(prime - 1) / 2` is a prime too, so the
powers of any number but 0, 1 and -1 repeat only after that many. (Modulo 2 ^ 127 - 1, those of 2 do after 127.) -/
def prime : Nat := 2305843009213691579

def points : Nat := 8

/-- The values of a term at the points. -/
abbrev Vals := Array Nat

def powMod (m a n : Nat) : Nat := Id.run do
  let mut (r, b, k) := (1 % m, a % m, n)
  while k != 0 do
    if k % 2 == 1 then r := r * b % m
    b := b * b % m
    k := k / 2
  return r

def Vals.const (n : Nat) : Vals := Array.replicate points n
def Vals.map2 (f : Nat → Nat → Nat) (x y : Vals) : Vals := Array.zipWith f x y
def Vals.add (m : Nat) (x y : Vals) : Vals := Vals.map2 (fun a b => (a + b) % m) x y
def Vals.sub (m : Nat) (x y : Vals) : Vals := Vals.map2 (fun a b => (a + (m - b)) % m) x y
def Vals.mul (m : Nat) (x y : Vals) : Vals := Vals.map2 (fun a b => a * b % m) x y
def Vals.neg (m : Nat) (x : Vals) : Vals := x.map fun a => (m - a) % m
/-- Inverses modulo `prime`, with `0⁻¹ = 0`. -/
def Vals.inv (x : Vals) : Vals := x.map (powMod prime · (prime - 2))
def Vals.isZero (x : Vals) : Bool := x.all (· == 0)

def absorb (tag : UInt64) (xs : Array Nat) : NormScan.Hash128 := Id.run do
  let mut s : NormScan.Hash128 := ⟨0x9e37 + tag, 0x79b9 ^^^ tag⟩
  for x in xs do
    s := NormScan.mix128 s 1 (UInt64.ofNat (x % 18446744073709551616))
    if x ≥ 18446744073709551616 then s := NormScan.mix128 s 2 (UInt64.ofNat (x / 18446744073709551616))
  return s

/-- A pseudorandom number below 2 ^ 128 from a tag and numbers. -/
def digest (tag : UInt64) (xs : Array Nat) : Nat :=
  let s := absorb tag xs
  s.h1.toNat * 18446744073709551616 + s.h2.toNat

/-- Pseudorandom values, one for each point, from a tag and numbers. -/
def mix (tag : UInt64) (xs : Array Nat) : Vals :=
  let s := absorb tag xs
  (Array.range points).map fun i => (NormScan.mix128 s 3 (UInt64.ofNat i)).h1.toNat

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

/-- What the bound variables of a term stand for. -/
structure Env where
  /-- Innermost last. -/
  vals  : Array Vals := #[]
  /-- How many groups of binders there are around it, to tell theirs apart. -/
  depth : Nat := 0

structure State where
  kinds  : ExprStructMap Kind := {}
  values : ExprStructMap Vals := {}
  exps   : ExprStructMap Vals := {}
  /-- How often `statement` may still evaluate one to tell its variables apart. -/
  fuel   : Nat := 4000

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

/-- What the values of `c * d` have in common for all numbers `c` but 0: their ratios. -/
def shape (d : Vals) : Vals := match d.find? (· != 0) with
  | some x => let i := powMod prime x (prime - 2); d.map (· * i % prime)
  | none => d

/-- Whether an exponent is not 0, whatever its variables are. -/
partial def nonzero (nat : Bool) (e : Expr) : Bool :=
  let e := e.consumeMData
  match lit? e, e.getAppFn, e.getAppArgs with
  | some n, _, _ => n != 0
  | _, .const ``Nat.succ _, #[_] => true
  | _, .const ``HAdd.hAdd _, #[_, _, _, _, a, b] => nat && (nonzero nat a || nonzero nat b)
  | _, .const ``HMul.hMul _, #[_, _, _, _, a, b] => nonzero nat a && nonzero nat b
  | _, .const ``Neg.neg _, #[_, _, a] => nonzero nat a
  | _, _, _ => false

mutual

/-- The values of `e`, modulo `prime - 1` for an exponent and modulo `prime` otherwise. -/
partial def value (exp : Bool) (env : Env) (e : Expr) : M Vals := do
  if !e.hasLooseBVars then
    let st ← get
    let cache := if exp then st.exps else st.values
    if let some v := cache[ExprStructEq.mk e]? then return v
  -- The key of a term without outer variables is the same wherever it is.
  let env := if e.hasLooseBVars then env else {}
  let m := if exp then prime - 1 else prime
  let v := (← value' exp m env e).map (· % m)
  if !e.hasLooseBVars then
    if exp then modify fun s => { s with exps := s.exps.insert (ExprStructEq.mk e) v }
    else modify fun s => { s with values := s.values.insert (ExprStructEq.mk e) v }
  return v

partial def value' (exp : Bool) (m : Nat) (env : Env) (e : Expr) : M Vals := do
  let e := NormScan.rewriteNormApp e.consumeMData.headBeta
  let v := value exp env
  let other : M Vals := do
    -- Keys of parts are always taken modulo `prime`, so an atom is the same thing in an exponent.
    let k := value false env
    let inner : Env := { vals := env.vals.push (mix 90 #[env.depth]), depth := env.depth + 1 }
    match e with
    | .app f a =>
      if let .const n _ := a.getAppFn then
        if ← isInstance n then return mix 1 ((← k f).push 0)
      return mix 1 ((← k f) ++ (← k a))
    | .lam _ t b _ => return mix 2 ((← k t) ++ (← value false inner b))
    | .forallE .. => statement env e
    | .letE _ t x b _ => return mix 5 ((← k t) ++ (← k x) ++ (← value false inner b))
    | .proj s i b => return mix 6 (#[ofName s, i] ++ (← k b))
    | .const n _ => return mix 4 #[ofName n]
    | .fvar id => return mix 9 #[ofName id.name]
    | .mvar id => return mix 10 #[ofName id.name]
    | .lit (.natVal n) => return .const n
    | .lit l => return mix 11 #[(hash l).toNat]
    | .sort l => return mix 7 #[if l.isZero then 0 else 1]
    | .bvar i => return env.vals[env.vals.size - 1 - i]?.getD (mix 12 #[i])
    | _ => return mix 8 #[e.hash.toNat]
  if !e.isApp then
    return ← if e.isConstOf ``Nat.zero then pure (.const 0) else other
  let args := e.getAppArgs
  let .const c _ := e.getAppFn | return ← other
  match c, args with
  | ``HAdd.hAdd, #[α, _, _, _, a, b] => if (← kindOf α).semiring then return .add m (← v a) (← v b) else other
  | ``HMul.hMul, #[α, _, _, _, a, b] => if (← kindOf α).semiring then return .mul m (← v a) (← v b) else other
  | ``HSub.hSub, #[α, _, _, _, a, b] => if (← kindOf α).ring then return .sub m (← v a) (← v b) else other
  | ``Neg.neg, #[α, _, a] => if (← kindOf α).ring then return .neg m (← v a) else other
  | ``Inv.inv, #[α, _, a] => if !exp && (← kindOf α).field then return .inv (← v a) else other
  | ``HDiv.hDiv, #[α, _, _, _, a, b] =>
    if !exp && (← kindOf α).field then return .mul m (← v a) (.inv (← v b)) else other
  | ``HSMul.hSMul, #[α, β, _, _, a, b] =>
    if (α == β || α.isConstOf ``Nat || α.isConstOf ``Int) && (← kindOf β).semiring then return .mul m (← v a) (← v b)
    else other
  | ``HPow.hPow, #[α, β, _, _, a, n] =>
    let kind ← kindOf α
    if !kind.semiring then other
    else if let some n := lit? n then return (← v a).map (powMod m · n)
    else if !exp && (β.isConstOf ``Nat || (β.isConstOf ``Int && kind.field)) then
      let x ← v a
      let k ← value true env n
      -- `0 ^ n` is 1 when `n` is 0.
      if x.isZero && !nonzero (β.isConstOf ``Nat) n then return mix 13 k
      return .map2 (powMod m) x k
    else other
  | ``OfNat.ofNat, #[α, _, _] => match lit? e with
    | some n => if (← kindOf α).semiring then return .const n else other
    | none => other
  | ``Nat.succ, #[a] => return .add m (← v a) (.const 1)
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
      return mix 22 (shape (Vals.sub prime (← value false env a) (← value false env b)))
    else other
  | _, _ => other

/-- The key of `∀ x₁ … xₙ, h₁ → … → t`, whatever the order of the variables and the hypotheses. Each variable is named
after the part it has: first its type, then the key of the whole statement with that variable marked, until no two have
the same name. Variables that still have play the same part, as `a` and `b` in `a * b = b * a`: one of them, no matter
which, gets another name, and when that tells none of the others apart, so does each of them. -/
partial def statement (env : Env) (e : Expr) : M Vals := do
  let mut types := #[]
  let mut body := e
  repeat
    let .forallE _ t b _ := body.consumeMData | break
    types := types.push t
    body := b
  let n := types.size
  let base := env.vals.size
  let depth := env.depth + 1
  -- A binder that nothing refers to is a hypothesis.
  let isVar := (Array.range n).map fun i => body.hasLooseBVar (n - 1 - i) ||
    (List.range (n - 1 - i)).any fun d => types[i + 1 + d]!.hasLooseBVar d
  let typeKey (vals : Array Vals) (i : Nat) : M Vals :=
    value false { vals := vals.extract 0 (base + i), depth } types[i]!
  -- The parts of the key: of each binder, and of the conclusion.
  let part (vals : Array Vals) (i : Nat) : M Vals := do
    if i == n then return ← value false { vals, depth } body
    let t ← typeKey vals i
    return if isVar[i]! then mix 91 (t ++ vals[base + i]!) else mix 92 t
  let whole (parts : Array Vals) : Vals :=
    mix 3 ((parts.extract 0 n).foldl (Vals.add prime) (.const 0) ++ parts[n]!)
  let parts (vals : Array Vals) : M (Array Vals) := (Array.range (n + 1)).mapM (part vals)
  -- The parts that a variable occurs in: the others stay as they are when it is marked.
  let places := (Array.range n).map fun i => (Array.range (n + 1)).filter fun j =>
    j == i || j > i && (if j == n then body else types[j]!).hasLooseBVar (j - 1 - i)
  let mut vals := env.vals
  for i in [0:n] do
    let name ← if isVar[i]! then (mix 93 <| ·.push depth) <$> typeKey vals i else pure (.const 0)
    vals := vals.push name
  let vars := (Array.range n).filter (isVar[·]!)
  let mut classes := 0
  -- Those that had the same name as the one that got another.
  let mut others : Array Nat := #[]
  repeat
    let mut names : Std.HashMap Vals Nat := {}
    for i in vars do names := names.insert vals[base + i]! (names.getD vals[base + i]! 0 + 1)
    let now := names
    let current := vals
    let same := vars.filter fun i => now.getD current[base + i]! 0 > 1
    if same.isEmpty then break
    if (← get).fuel < same.size then
      -- Too large: by position after all.
      for i in same do vals := vals.set! (base + i) (mix 96 #[depth, i])
      break
    if names.size > classes then
      -- One more is the renamed variable itself.
      if names.size > classes + 1 then others := #[]
      classes := names.size
      modify fun s => { s with fuel := s.fuel - same.size }
      let before ← parts current
      for i in same do
        let v := current[base + i]!
        let marked := current.set! (base + i) (mix 95 v)
        let mut now := before
        for j in places[i]! do now := now.set! j (← part marked j)
        vals := vals.set! (base + i) (mix 94 (v ++ whole now))
    else if others.size > 1 then
      -- That told none of the others apart: they are interchangeable.
      for i in others, k in [0:others.size] do vals := vals.set! (base + i) (mix 98 (current[base + i]!.push k))
      others := #[]
    else
      let least := same.foldl (init := same[0]!) fun j i =>
        if compare current[base + i]!.toList current[base + j]!.toList == .lt then i else j
      others := same.filter fun i => i != least && current[base + i]! == current[base + least]!
      vals := vals.set! (base + least) (mix 97 current[base + least]!)
  return whole (← parts vals)

/-- `a ≤ b` is `0 ≤ b - a`; `¬ a ≤ b` is `b < a` in a linear order; and `a < b` is `a + 1 ≤ b` on whole numbers. Not up
to a factor, as for equations: the values do not show its sign. -/
partial def order (env : Env) (neg strict : Bool) (α a b : Expr) (other : M Vals) : M Vals := do
  let kind ← kindOf α
  unless (kind.ring || kind.isNat) && (!neg || kind.linear) do return ← other
  let (a, b, strict) := if neg then (b, a, !strict) else (a, b, strict)
  let d := Vals.sub prime (← value false env b) (← value false env a)
  if kind.whole then return mix 20 (if strict then Vals.sub prime d (.const 1) else d)
  return mix (if strict then 21 else 20) d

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
  /-- A hypothesis that says the same as the target, for an equation up to a factor. -/
  hyp?   : Option Name
  /-- Terms `e` for `linear_combination e`, the simplest first. -/
  combos : Array String := #[]

/-- The two sides of an equation in a commutative ring, and the ring. -/
def ringEq? (type : Expr) : M (Option (Expr × Vals)) := do
  let (``Eq, #[α, a, b]) := type.consumeMData.getAppFnArgs | return none
  unless (← kindOf α).ring do return none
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
  let field := (← kindOf α).field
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
  modify fun s => { s with fuel := 4000 }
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
      let kind ← kindOf α
      if kind.semiring then pure ((← value false {} a) == (← value false {} b)) else pure false
    | _ => pure false
  let mut combos ← if identity then pure #[] else combinations target
  -- Not when it is a hypothesis as it stands; for a multiple of one, `linarith` may not do, as in `ZMod 3`.
  if let some h := hyp? then
    if combos.any fun c => c == toString h || c == s!"-{h}" then combos := #[]
  return { target := digest 51 t, prop, hyps, identity, hyp?, combos }

end AlgebraKey
