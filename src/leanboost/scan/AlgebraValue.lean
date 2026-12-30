import Lean
import NormScan

/-! A key for expressions that is the same for everything ring arithmetic makes equal.

Each variable, and each term that is no arithmetic, gets pseudorandom values at a few points, and `+`, `*`, `-`, powers
and numerals are computed on the values modulo a prime. Two terms that are equal as polynomials always get the same
values; two that are not get the same ones with negligible probability (Schwartz-Zippel), but for `(-1) ^ n`: it is 1 or
-1 at each point, so it looks like 1 at all of them once in `2 ^ points` times. A function's key is computed from its
arguments' keys, so `f (x + y)` and `f (y + x)` agree too. So do equations when one is a multiple of the other, and
statements whose variables and hypotheses come in another order (`statement`).

The `.olean` scanner (`Scan.lean`) and the session worker both link this module. What it has to know about types and
instances comes from an `Oracle`: Lean's elaborator for a goal, and `byName` for the statement of a theorem, since the
scanner has no environment.

A key only suggests: subtraction on `ℕ` is a function like any other, but division is taken as `x * y⁻¹` with
`x * x⁻¹ = 1`, which needs `x ≠ 0`, and `2 * a = 2 * b` says less than `a = b` in some rings. Whatever a key proposes
has to be checked by Lean. -/

open Lean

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
    s := NormScan.mix128 s 1 (UInt64.ofNat x)
    let high := x >>> 64
    if high != 0 then s := NormScan.mix128 s 2 (UInt64.ofNat high)
  return s

/-- A pseudorandom number below 2 ^ 128 from a tag and numbers. -/
def digest (tag : UInt64) (xs : Array Nat) : Nat :=
  let s := absorb tag xs
  s.h1.toNat * 18446744073709551616 + s.h2.toNat

/-- Pseudorandom values, one for each point, from a tag and numbers. -/
def mix (tag : UInt64) (xs : Array Nat) : Vals :=
  let s := absorb tag xs
  -- Reduced here, since numbers below 2 ^ 63 are much faster.
  (Array.range points).map fun i => ((NormScan.mix128 s 3 (UInt64.ofNat i)).h1 % prime.toUInt64).toNat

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
  deriving Inhabited

/-- That of `ℝ`. -/
def Kind.all : Kind := { semiring := true, ring := true, field := true, linear := true }

/-- What the bound variables of a term stand for. -/
structure Env where
  /-- Innermost last, as in the other arrays. -/
  vals  : Array Vals := #[]
  /-- For a variable that is a type: the arithmetic that its instances give it. -/
  kinds : Array Kind := #[]
  /-- The class of a variable that is an instance, for others nothing. -/
  insts : Array Name := #[]
  /-- How many groups of binders there are around it, to tell theirs apart. -/
  depth : Nat := 0
  /-- Another one for each environment, so that values in it can be kept. -/
  id    : Nat := 0
  deriving Inhabited

structure State where
  kinds  : ExprStructMap Kind := {}
  values : ExprStructMap Vals := {}
  exps   : ExprStructMap Vals := {}
  /-- The values of terms with bound variables, for the `Env` with this `id`. -/
  inEnv  : Std.HashMap (Nat × ExprStructEq) Vals := {}
  envs   : Nat := 0
  /-- How often `statement` may still evaluate one to tell its variables apart. -/
  fuel   : Nat := 4000
  /-- How many terms with bound variables may still be evaluated: one with much sharing is huge when written out. -/
  steps  : Nat := 1000000000

/-- What the key has to know about the constants in a term. -/
structure Oracle where
  /-- The arithmetic of a type without bound variables. -/
  kind   : Expr → EIO Exception Kind
  isInst : Env → Expr → EIO Exception Bool
  /-- For the key of a statement as the case of a lemma about every ring: the type in the place of the ring. It has all
  the arithmetic there is. -/
  type   : Name := .anonymous

abbrev KeyM := ReaderT Oracle (StateRefT' IO.RealWorld State (EIO Exception))

def Env.get? (as : Array α) (i : Nat) : Option α := if i < as.size then as[as.size - 1 - i]? else none

def kindOf (env : Env) (α : Expr) : KeyM Kind := do
  if let .bvar i := α then return (Env.get? env.kinds i).getD {}
  if α.isConstOf (← read).type then return .all
  if α.hasLooseBVars then return {}
  if let some k := (← get).kinds[ExprStructEq.mk α]? then return k
  let k ← (← read).kind α
  modify fun s => { s with kinds := s.kinds.insert (ExprStructEq.mk α) k }
  return k

/-- The arithmetic that an instance of the class `c` gives a type. -/
def ofClass (c : Name) : Kind :=
  let semiring := [`CommSemiring, `Semifield, `CanonicallyOrderedCommSemiring, `LinearOrderedCommSemiring,
    `LinearOrderedSemifield, `StrictOrderedCommSemiring, `OrderedCommSemiring].contains c
  let field := [`Field, `LinearOrderedField, `NormedField, `NontriviallyNormedField, `DenselyNormedField, `RCLike,
    `ConditionallyCompleteLinearOrderedField, `NormedLinearOrderedField].contains c
  let ring := field || [`CommRing, `EuclideanDomain, `NormedCommRing, `SeminormedCommRing, `OrderedCommRing,
    `StrictOrderedCommRing, `LinearOrderedCommRing].contains c
  { semiring := semiring || ring, ring, field
    linear := [`LinearOrder, `LinearOrderedField, `LinearOrderedCommRing, `LinearOrderedSemifield,
      `LinearOrderedCommSemiring, `ConditionallyCompleteLinearOrderedField, `NormedLinearOrderedField].contains c }

/-- What stands for the type that a general key is about. -/
def theType : Vals := mix 14 #[]

def Kind.or (a b : Kind) : Kind :=
  { semiring := a.semiring || b.semiring, ring := a.ring || b.ring, field := a.field || b.field
    linear := a.linear || b.linear, whole := a.whole || b.whole, isNat := a.isNat || b.isNat }

def lit? (e : Expr) : Option Nat := match e with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

def newEnv : KeyM Nat := modifyGet fun s => (s.envs + 1, { s with envs := s.envs + 1 })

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

/-- The class of an instance variable of type `t`. -/
def classOf (t : Expr) : Name := match t.getForallBody.getAppFn with
  | .const n _ => n
  | _ => `_

/-- A statement taken apart, and what its variables and hypotheses got as names. -/
structure Statement where
  types : Array Expr
  body  : Expr
  infos : Array BinderInfo
  isVar : Array Bool
  /-- The type that a general key is about, and its instances. -/
  hidden : Array Bool
  /-- The part of the key that comes from each binder, then from the conclusion. -/
  parts : Array Vals
  key   : Vals
  /-- For the conclusion: the last `types.size` values are those of the binders. -/
  env   : Env
  deriving Inhabited

def Statement.name (s : Statement) (i : Nat) : Vals := s.env.vals[s.env.vals.size - s.types.size + i]!

mutual

/-- The values of `e`, modulo `prime - 1` for an exponent and modulo `prime` otherwise. -/
partial def value (exp : Bool) (env : Env) (e : Expr) : KeyM Vals := do
  let st ← get
  let keep := e.isApp && !exp
  if e.hasLooseBVars then
    if keep then
      if let some v := st.inEnv[(env.id, ExprStructEq.mk e)]? then return v
    if st.steps == 0 then throw (.error .missing "too large for a key")
    modify fun s => { s with steps := s.steps - 1 }
  else
    let cache := if exp then st.exps else st.values
    if let some v := cache[ExprStructEq.mk e]? then return v
  -- The key of a term without outer variables is the same wherever it is.
  let env := if e.hasLooseBVars then env else {}
  let m := if exp then prime - 1 else prime
  let v := (← value' exp m env e).map (· % m)
  if e.hasLooseBVars then
    if keep then modify fun s => { s with inEnv := s.inEnv.insert (env.id, ExprStructEq.mk e) v }
  else
    if exp then modify fun s => { s with exps := s.exps.insert (ExprStructEq.mk e) v }
    else modify fun s => { s with values := s.values.insert (ExprStructEq.mk e) v }
  return v

partial def value' (exp : Bool) (m : Nat) (env : Env) (e : Expr) : KeyM Vals := do
  let e := NormScan.rewriteNormApp e.consumeMData.headBeta
  let v := value exp env
  -- Under one more variable.
  let under (b : Expr) : KeyM Vals := do
    let inner : Env :=
      { vals := env.vals.push (mix 90 #[env.depth]), kinds := env.kinds.push {}, insts := env.insts.push .anonymous
        depth := env.depth + 1, id := ← newEnv }
    value false inner b
  let other : KeyM Vals := do
    -- Keys of parts are always taken modulo `prime`, so an atom is the same thing in an exponent.
    let k := value false env
    match e with
    | .app f a =>
      if ← (← read).isInst env a then return mix 1 ((← k f).push 0)
      return mix 1 ((← k f) ++ (← k a))
    | .lam _ t b _ => return mix 2 ((← k t) ++ (← under b))
    | .forallE .. => return (← statement env e).key
    | .letE _ t x b _ => return mix 5 ((← k t) ++ (← k x) ++ (← under b))
    | .proj s i b => return mix 6 (#[ofName s, i] ++ (← k b))
    | .const n _ => return if (← read).type == n then theType else mix 4 #[ofName n]
    | .fvar id => return mix 9 #[ofName id.name]
    | .mvar id => return mix 10 #[ofName id.name]
    | .lit (.natVal n) => return .const n
    | .lit l => return mix 11 #[(hash l).toNat]
    | .sort l => return mix 7 #[if l.isZero then 0 else 1]
    | .bvar i => return (Env.get? env.vals i).getD (mix 12 #[i])
    | _ => return mix 8 #[e.hash.toNat]
  if !e.isApp then
    return ← if e.isConstOf ``Nat.zero then pure (.const 0) else other
  let args := e.getAppArgs
  let .const c _ := e.getAppFn | return ← other
  match c, args with
  | ``HAdd.hAdd, #[α, _, _, _, a, b] => if (← kindOf env α).semiring then return .add m (← v a) (← v b) else other
  | ``HMul.hMul, #[α, _, _, _, a, b] => if (← kindOf env α).semiring then return .mul m (← v a) (← v b) else other
  | ``HSub.hSub, #[α, _, _, _, a, b] => if (← kindOf env α).ring then return .sub m (← v a) (← v b) else other
  | ``Neg.neg, #[α, _, a] => if (← kindOf env α).ring then return .neg m (← v a) else other
  | ``Inv.inv, #[α, _, a] => if !exp && (← kindOf env α).field then return .inv (← v a) else other
  | ``HDiv.hDiv, #[α, _, _, _, a, b] =>
    if !exp && (← kindOf env α).field then return .mul m (← v a) (.inv (← v b)) else other
  | ``HSMul.hSMul, #[α, β, _, _, a, b] =>
    if (α == β || α.isConstOf ``Nat || α.isConstOf ``Int) && (← kindOf env β).semiring then
      return .mul m (← v a) (← v b)
    else other
  | ``HPow.hPow, #[α, β, _, _, a, n] =>
    let kind ← kindOf env α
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
    | some n => if (← kindOf env α).semiring then return .const n else other
    | none => other
  | ``Nat.succ, #[a] => return .add m (← v a) (.const 1)
  | ``Nat.cast, #[α, _, a] | ``Int.cast, #[α, _, a] | `Rat.cast, #[α, _, a] =>
    if (← kindOf env α).semiring then v a else other
  | ``LE.le, #[α, _, a, b] => order env false false α a b other
  | ``LT.lt, #[α, _, a, b] => order env false true α a b other
  | ``Not, #[a] =>
    let a := NormScan.rewriteNormApp a.consumeMData
    match a.getAppFn, a.getAppArgs with
    | .const ``LE.le _, #[α, _, x, y] => order env true false α x y other
    | .const ``LT.lt _, #[α, _, x, y] => order env true true α x y other
    | _, _ => other
  | ``Eq, #[α, a, b] =>
    let kind ← kindOf env α
    if kind.ring || kind.isNat then
      return mix 22 (shape (Vals.sub prime (← value false env a) (← value false env b)))
    else other
  | _, _ => other

/-- `∀ x₁ … xₙ, h₁ → … → t`, whatever the order of the variables and the hypotheses. Each variable is named
after the part it has: first its type, then the key of the whole statement with that variable marked, until no two have
the same name. Variables that still have play the same part, as `a` and `b` in `a * b = b * a`: one of them, no matter
which, gets another name, and when that tells none of the others apart, so does each of them. -/
partial def statement (env : Env) (e : Expr) : KeyM Statement := do
  let mut types : Array Expr := #[]
  let mut infos : Array BinderInfo := #[]
  let mut body : Expr := e
  repeat
    let .forallE _ t b bi := body.consumeMData | break
    types := types.push t
    infos := infos.push bi
    body := b
  let n := types.size
  let base := env.vals.size
  let depth := env.depth + 1
  -- A binder that nothing refers to is a hypothesis.
  let isVar := (Array.range n).map fun i => body.hasLooseBVar (n - 1 - i) ||
    (List.range (n - 1 - i)).any fun d => types[i + 1 + d]!.hasLooseBVar d
  let mut kinds := env.kinds ++ Array.replicate n ({} : Kind)
  for i in [0:n] do
    let t : Expr := types[i]!
    if let .const c _ := t.getAppFn then
      if let some (Expr.bvar j) := t.getAppArgs[0]? then
        if j < i then kinds := kinds.modify (base + i - 1 - j) (·.or (ofClass c))
  let allKinds := kinds
  let insts := env.insts ++
    Array.zipWith (fun bi t => if bi == .instImplicit then classOf t else .anonymous) infos types
  -- What the first `i` variables stand for.
  let upTo (vals : Array Vals) (i : Nat) : KeyM Env := return {
    vals := vals.extract 0 (base + i), kinds := allKinds.extract 0 (base + i), insts := insts.extract 0 (base + i)
    depth, id := ← newEnv }
  let typeKey (vals : Array Vals) (i : Nat) : KeyM Vals := do
    value false (← upTo vals i) types[i]!
  -- The parts of the key: of each binder, and of the conclusion.
  let part (vals : Array Vals) (i : Nat) : KeyM Vals := do
    if i == n then return ← value false (← upTo vals n) body
    let t ← typeKey vals i
    return if isVar[i]! then mix 91 (t ++ vals[base + i]!) else mix 92 t
  let whole (parts : Array Vals) : Vals :=
    mix 3 ((parts.extract 0 n).foldl (Vals.add prime) (.const 0) ++ parts[n]!)
  let parts (vals : Array Vals) : KeyM (Array Vals) := (Array.range (n + 1)).mapM (part vals)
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
  let parts ← parts vals
  return {
    types, body, infos, isVar, hidden := Array.replicate n false, parts, key := whole parts, env := ← upTo vals n }

/-- `a ≤ b` is `0 ≤ b - a`; `¬ a ≤ b` is `b < a` in a linear order; and `a < b` is `a + 1 ≤ b` on whole numbers. Not up
to a factor, as for equations: the values do not show its sign. -/
partial def order (env : Env) (neg strict : Bool) (α a b : Expr) (other : KeyM Vals) : KeyM Vals := do
  let kind ← kindOf env α
  unless (kind.ring || kind.isNat) && (!neg || kind.linear) do return ← other
  let (a, b, strict) := if neg then (b, a, !strict) else (a, b, strict)
  let d := Vals.sub prime (← value false env b) (← value false env a)
  if kind.whole then return mix 20 (if strict then Vals.sub prime d (.const 1) else d)
  return mix (if strict then 21 else 20) d

end

/-- What stands for `R` in the general key of a lemma `∀ R [CommRing R], …`, and, followed by its class, for an
instance. -/
def ringType : Name := `AlgebraKey.ringType
def ringInst : Name := `AlgebraKey.ringInst

/-- How the names of instances end that do not start with `inst`. -/
def classEnds : List String := ["ring", "field", "group", "monoid", "semigroup", "space", "order", "lattice", "module",
  "algebra", "category", "norm", "dvd", "setlike", "funlike", "fintype"]

/-- What can be told from the names alone, the same for the scanner, which has no environment, and for the worker. -/
def byName : Oracle where
  kind α := pure <| match α with
    | .const ``Nat _ => { semiring := true, linear := true, whole := true, isNat := true }
    | .const ``Int _ => { semiring := true, ring := true, linear := true, whole := true }
    | .const `Rat _ | .const `Real _ => { semiring := true, ring := true, field := true, linear := true }
    | .const `Complex _ => { semiring := true, ring := true, field := true }
    | _ => {}
  isInst env e := pure (go env e).isSome
  type := ringType
where
  /-- The last part of the name of the class that `e` is an instance of, empty if it does not show. -/
  go (env : Env) (e : Expr) : Option String := match e.getAppFn with
    | .bvar i => match Env.get? env.insts i with
      | some (.str _ s) => some s
      | _ => none
    | .const (.str p s) _ =>
      let first (i : Nat) (p : Char → Bool) := ((s.toList[i]?).map p).getD false
      -- The class of the last argument, if that is an instance.
      let last := match e with
        | .app _ a => go env a
        | _ => none
      if p == ringInst then some s
      else if s.startsWith "inst" && (s.length == 4 || first 4 Char.isUpper) then some ""
      -- `CommRing.toRing inst`, but neither `Equiv.toEmbedding e` nor `Measure.toFinite μ inst`.
      else if s.startsWith "to" && first 2 Char.isUpper then do
        let c ← last
        let .str _ q := p | none
        guard (c == "" || c == q)
        some (String.ofList (s.toList.drop 2))
      -- `Real.commRing` and `semigroupDvd inst`, but not `PowerSeries.order f`.
      else if first 0 Char.isLower && (!e.isApp || last.isSome) &&
          (s == "id" || classEnds.any (s.toLower.endsWith ·)) then
        some ""
      else none
    | _ => none

/-- A theorem's statement by name alone, if it is not too large. `cache` keeps what does not depend on the theorem. -/
def ofTheorem (type : Expr) (cache : IO.Ref State) : BaseIO (Option Statement) := do
  cache.modify fun s => { s with fuel := 400, steps := 50000, inEnv := {}, envs := 0 }
  let r ← (statement {} type byName cache).toBaseIO
  return r.toOption

/-- The type that a lemma `∀ R [CommRing R], …` is about: the only variable that is a type with instances. -/
def ringVar? (type : Expr) : Option Nat := do
  let mut type := type.consumeMData
  let mut sorts : Array Bool := #[]
  let mut found : Option Nat := none
  while true do
    let .forallE _ t b bi := type | break
    if bi == .instImplicit then
      if let some (Expr.bvar j) := (t.getAppArgs[0]? : Option Expr) then
        let i := sorts.size - 1 - j
        if j < sorts.size && sorts[i]! then
          if found.any (· != i) then failure
          found := some i
    sorts := sorts.push t.isSort
    type := b.consumeMData
  found

/-- The lemma `type` for `ringType` in the place of its variable `r`, and which variables that leaves out. -/
partial def forRingType (r : Nat) (type : Expr) (hidden : Array Bool := #[]) : Expr × Array Bool :=
  match type with
  | .mdata _ e => forRingType r e hidden
  | .forallE n t b bi =>
    let rest (x : Expr) := forRingType r (b.instantiate1 x) (hidden.push true)
    if hidden.size == r then rest (.const ringType [])
    else if bi == .instImplicit && (t.getAppArgs[0]?.any (·.isConstOf ringType)) then
      rest (.const (.str ringInst (match classOf t with | .str _ s => s | _ => "")) [])
    else
      let (b, hidden) := forRingType r b (hidden.push false)
      (.forallE n t b bi, hidden)
  | _ => (type, hidden)

/-- The same for a lemma about every ring or the like, with the key that its case for any one type has. -/
def ofGeneral (type : Expr) (cache : IO.Ref State) : BaseIO (Option Statement) := do
  let some r := ringVar? type | return none
  let (type, hidden) := forRingType r type
  let some s ← ofTheorem type cache | return none
  -- With the variables where they are in `type`.
  let spread {α : Type} (as : Array α) (other : α) : Array α := Id.run do
    let mut out := #[]
    let mut next := 0
    for h in hidden do
      out := out.push (if h then other else as[next]?.getD other)
      unless h do next := next + 1
    return out ++ as.extract next as.size
  return some { s with
    types := spread s.types (.const ringType []), infos := spread s.infos .instImplicit, isVar := spread s.isVar false
    hidden, parts := spread s.parts (.const 0)
    env := { s.env with vals := spread s.env.vals (.const 0) } }

/-- Whether the conclusion is an equation that arithmetic alone proves, but for divisions by 0. -/
def Statement.trivial (s : Statement) : Bool := s.parts.back? == some (mix 22 (Vals.const 0))

/-- And there are no hypotheses. -/
def Statement.identity (s : Statement) : Bool := s.trivial &&
  (List.range s.types.size).all (fun i => s.isVar[i]! || s.infos[i]! == .instImplicit)

/-- The key that the index stores: below 2 ^ 63, for SQLite. -/
def Statement.stored (s : Statement) : Nat := digest 60 s.key / 2 ^ 65

end AlgebraKey
