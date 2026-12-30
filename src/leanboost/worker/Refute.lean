/-
Copyright (c) 2026 Rudy Alvarez. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-!
# Searching for values that make a goal false

`refute` reads a goal and its hypotheses as arithmetic over `Nat`, `Int`, `Rat`, `Real`, `Bool` and `Prop`, looks for
values of the variables that satisfy the hypotheses and break the goal, and has Lean prove what it found. The search
is only a search: its arithmetic is exact, but the answer counts as `confirmed` only when the kernel accepts a proof
that the statement fails at those values.

* Functions of the file are compiled and run (`Code`); definitions about real numbers are unfolded instead.
* A number that cannot be read, such as `Real.exp x` or `xs.length`, is an atom: it may take any value, as in `omega`
  and `linarith`. Any other such part is `unknown`, and truth is three-valued. If the values found depend on an atom
  or on a hypothesis that stays unknown, the goal is not shown to be false; it is shown not to follow by arithmetic
  from what could be read.
-/

open Lean Meta Elab

namespace LeanBoostSession.Refute

/-! ## Terms and formulas -/

inductive Ty where
  | nat | int | rat | real | bool | prop
  deriving BEq, Inhabited

inductive Un where
  | neg | inv | abs | toNat | floor | ceil | natFloor | natCeil | sqrt
  deriving BEq, Inhabited

inductive Bin where
  | add | sub | mul | div | mod | pow | min | max
  deriving BEq, Inhabited

inductive Cmp where
  | eq | le | lt | dvd
  deriving BEq, Inhabited

mutual
inductive Tm where
  | lit (v : Rat)
  /-- A variable; `Bool`s and `Prop`s are 0 or 1. -/
  | var (i : Nat)
  | un (o : Un) (ty : Ty) (a : Tm)
  | bin (o : Bin) (ty : Ty) (a b : Tm)
  | ite (c : Fm) (a b : Tm)
  /-- A function variable applied to arguments. -/
  | app (f : Nat) (args : Array Tm)
  /-- A compiled term of the file, and the variables it reads. -/
  | code (k : Nat) (vars : Array Nat)
  | unknown

inductive Fm where
  | lit (b : Bool)
  | cmp (c : Cmp) (ty : Ty) (a b : Tm)
  | and (a b : Fm)
  | or (a b : Fm)
  | imp (a b : Fm)
  | iff (a b : Fm)
  | not (a : Fm)
  | all (i : Nat) (ty : Ty) (body : Fm)
  | ex (i : Nat) (ty : Ty) (body : Fm)
  /-- A term that is 0 or 1. -/
  | tm (a : Tm)
  | unknown
end

instance : Inhabited Tm := ⟨.unknown⟩
instance : Inhabited Fm := ⟨.unknown⟩

/-- A compiled term: from the values of the variables and the function variables to its value. -/
abbrev Code := Array Rat → Array (Array Rat → Rat) → Rat

/-! ## Evaluation -/

/-- Numbers with more bits than this are not computed, only bounded by powers of 2 (`Val.big`). -/
def maxBits : Nat := 4096

/-- A value: a number, or one too large to write down, `2 ^ lo ≤ v < 2 ^ hi`, and `v = 2 ^ lo` when `exact`. Its
exponents are enough for most comparisons, as in `x < 2 ^ (48 * (2 ^ m) ^ 4)`. -/
inductive Val where
  | num (v : Rat)
  | big (lo hi : Nat) (exact : Bool)
  deriving Inhabited

def Val.num? : Val → Option Rat
  | .num v => some v
  | .big .. => none

def ratBits (r : Rat) : Nat := r.num.natAbs.log2 + r.den.log2

def ratPow (x : Rat) (n : Nat) : Option Rat :=
  if x == 0 then some (if n == 0 then 1 else 0)
  else if x == 1 then some 1
  else if (ratBits x + 1) * n > maxBits then none
  else some (mkRat (x.num ^ n) (x.den ^ n))

def ratInv (x : Rat) : Rat := if x == 0 then 0 else 1 / x

def ratZPow (x : Rat) (n : Int) : Option Rat :=
  if n ≥ 0 then ratPow x n.toNat else (ratPow x n.natAbs).map ratInv

partial def natSqrtAux (n x : Nat) : Nat :=
  let y := (x + n / x) / 2
  if y < x then natSqrtAux n y else x

def natSqrt (n : Nat) : Nat := if n == 0 then 0 else natSqrtAux n (2 ^ (n.log2 / 2 + 1))

/-- The square root, when it is rational. -/
def ratSqrt (x : Rat) : Option Rat :=
  if x ≤ 0 then some 0
  else
    let a := natSqrt x.num.natAbs
    let b := natSqrt x.den
    if a * a == x.num.natAbs && b * b == x.den then some (mkRat a b) else none

def evalUn (o : Un) (ty : Ty) (x : Rat) : Option Rat :=
  match o with
  | .neg => some (-x)
  | .inv => if ty == .rat || ty == .real then some (ratInv x) else none
  | .abs => some (if x < 0 then -x else x)
  | .toNat => some (if x < 0 then 0 else x)
  | .floor => some x.floor
  | .ceil => some x.ceil
  | .natFloor => some (if x < 0 then 0 else x.floor)
  | .natCeil => some (if x < 0 then 0 else x.ceil)
  | .sqrt => ratSqrt x

def evalBin (o : Bin) (ty : Ty) (x y : Rat) : Option Rat :=
  match o with
  | .add => some (x + y)
  | .sub => some (if ty == .nat && x < y then 0 else x - y)
  | .mul => if ratBits x + ratBits y > maxBits then none else some (x * y)
  | .div =>
    match ty with
    | .nat | .int => some ((x.num / y.num : Int) : Rat)
    | _ => some (x * ratInv y)
  | .mod =>
    match ty with
    | .nat | .int => some ((x.num % y.num : Int) : Rat)
    | _ => none
  | .pow =>
    if y.den == 1 then ratZPow x y.num
    -- `Real.rpow` at a half: exact when the root is.
    else if y.den == 2 && x ≥ 0 then do ratZPow (← ratSqrt x) y.num
    else none
  | .min => some (if x ≤ y then x else y)
  | .max => some (if x ≤ y then y else x)

/-- `x ^ n` for a whole number `x ≥ 2`, by its exponents. -/
def bigPow (x : Rat) (n : Nat) : Option Val :=
  if x.den != 1 || x < 2 then none
  else
    let log := x.num.toNat.log2
    let exact := x.num.toNat == 2 ^ log
    if n.log2 > maxBits then none
    else some (.big (log * n) (if exact then log * n + 1 else (log + 1) * n) exact)

/-- Bounds `2 ^ lo ≤ v < 2 ^ hi` of a whole number `v ≥ 1`, and whether `v = 2 ^ lo`. -/
def Val.exponents? : Val → Option (Nat × Nat × Bool)
  | .num v =>
    if v.den != 1 || v < 1 then none
    else let log := v.num.toNat.log2; some (log, log + 1, v.num.toNat == 2 ^ log)
  | .big lo hi exact => some (lo, hi, exact)

def Val.un (o : Un) (ty : Ty) : Val → Option Val
  | .num v => (evalUn o ty v).map .num
  | v => match o with
    | .abs | .toNat | .floor | .ceil | .natFloor | .natCeil => some v
    | _ => none

def Val.bin (o : Bin) (ty : Ty) (x y : Val) : Option Val :=
  match x, y with
  | .num a, .num b =>
    match evalBin o ty a b, o with
    | some r, _ => some (.num r)
    | none, .pow => if b.den == 1 && b ≥ 0 then bigPow a b.num.toNat else none
    | none, .mul => product
    | none, _ => none
  | _, _ =>
    let zero : Val → Bool | .num v => v == 0 | _ => false
    match o with
    | .add => if zero x then some y else if zero y then some x else do
        let (l, h, _) ← x.exponents?
        let (l', h', _) ← y.exponents?
        return .big (max l l') (max h h' + 1) false
    | .mul => if zero x || zero y then some (.num 0) else product
    | .pow => match x, y with
      | .big lo hi exact, .num n =>
        if n.den != 1 || n < 0 || n.num.toNat.log2 > maxBits then none
        else if n == 0 then some (.num 1)
        else some (.big (lo * n.num.toNat) (if exact then lo * n.num.toNat + 1 else hi * n.num.toNat) exact)
      | _, _ => none
    | .sub => if zero y then some x else do
        let (l, h, _) ← x.exponents?
        let (l', h', _) ← y.exponents?
        if ty == .nat && h ≤ l' then return .num 0
        -- At least half of `x` is left.
        if h' < l then return .big (l - 1) h false
        none
    | .div => do
        guard (ty == .nat || ty == .int)
        if zero x then return .num 0
        let (l, h, _) ← x.exponents?
        let (l', h', _) ← y.exponents?
        if h ≤ l' then return .num 0
        if l > h' + maxBits then return .big (l - h') (h - l') false
        none
    | .mod => do
        guard (ty == .nat || ty == .int)
        if zero x then return .num 0
        let (_, h, _) ← x.exponents?
        let (l', _, _) ← y.exponents?
        if h ≤ l' then return x
        none
    | .min | .max => do
        if zero x then return if o == .min then x else y
        if zero y then return if o == .min then y else x
        let (l, h, _) ← x.exponents?
        let (l', h', _) ← y.exponents?
        if h ≤ l' then return if o == .min then x else y
        if h' ≤ l then return if o == .min then y else x
        none
where
  product : Option Val := do
    let (l, h, e) ← x.exponents?
    let (l', h', e') ← y.exponents?
    return .big (l + l') (if e && e' then l + l' + 1 else h + h') (e && e')

def evalCmp (c : Cmp) (ty : Ty) (x y : Rat) : Option Bool :=
  match c with
  | .eq => some (x == y)
  | .le => some (x ≤ y)
  | .lt => some (x < y)
  | .dvd =>
    match ty with
    | .nat | .int => some (if x == 0 then y == 0 else y.num % x.num == 0)
    | _ => some (x != 0 || y == 0)

def Val.cmp (c : Cmp) (ty : Ty) (x y : Val) : Option Bool :=
  match x, y with
  | .num a, .num b => evalCmp c ty a b
  | _, _ => do
    let below (v : Val) : Bool := match v with | .num v => v < 1 | _ => false
    let less ← if below x then some true else if below y then some false else do
      let (l, h, e) ← x.exponents?
      let (l', h', e') ← y.exponents?
      if h ≤ l' then some true
      else if h' ≤ l then some false
      else if e && e' && l == l' then none
      else failure
    match c with
    | .le | .lt => return less
    | .eq => return false
    | .dvd => none
  <|> do
    -- Two equal powers of 2.
    let (l, _, e) ← x.exponents?
    let (l', _, e') ← y.exponents?
    guard (e && e' && (l == l' || c == .dvd))
    match c with
    | .eq | .le => return true
    | .lt => return false
    | .dvd => return l ≤ l'

/-- The values that a function variable can take, by the type they belong to. -/
def fnValues : Ty → Array Rat
  | .nat => #[0, 1, 2, 3, 5]
  | .int => #[0, 1, -1, 2, -2, 3]
  | .rat | .real => #[0, 1, -1, 2, 1/2, -1/2, 3]
  | .bool | .prop => #[0, 1]

/-- The first functions to try, as `q * a ^ 2 + b * a + c` in their first argument. -/
def polynomials (ty : Ty) : Array (Rat × Rat × Rat) :=
  (#[(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 2, 1), (0, 2, 2), (0, 0, 2), (0, 0, 3), (0, 3, 2), (1, 0, 0),
      (1, 1, 1)] : Array (Rat × Rat × Rat)) ++
    (if ty matches .int | .rat | .real then #[(0, -1, 0), (0, 0, -1), (-1, 0, 0), (0, 2, 0)] else #[])

/-- The polynomial that function number `seed` is, if it is one. -/
def polynomial? (ty argTy : Ty) (seed : Rat) : Option (Rat × Rat × Rat) := do
  let p ← (polynomials ty)[seed.num.natAbs]?
  guard (ty != .bool && ty != .prop)
  guard (argTy == ty || (p.1 == 0 && p.2.1 == 0))
  return p

/-- Function number `seed` with values in `ty`: a polynomial for the first ones, then random. -/
def fnVal (ty : Ty) (argTy : Ty) (seed : Rat) (args : Array Rat) : Rat :=
  match polynomial? ty argTy seed with
  | some (q, b, c) => let a := args.getD 0 0; q * a * a + b * a + c
  | none =>
    if seed == 0 then 0
    else if seed == 1 then 1
    else
      let vs := fnValues ty
      let h := args.foldl (init := mixHash 7919 (hash seed.num.natAbs)) fun h a =>
        mixHash (mixHash h (hash a.num)) (hash a.den)
      vs[(h >>> 7).toNat % vs.size]!

structure FnSig where
  args : Array Ty
  res  : Ty
  deriving Inhabited

/-- What evaluation needs besides the values: the compiled terms and the types of the function variables. -/
structure Defs where
  codes : Array Code := #[]
  /-- By variable; `none` for one that is not a function. -/
  fns   : Array (Option FnSig) := #[]

def Defs.fn (d : Defs) (env : Array Rat) (i : Nat) (args : Array Rat) : Rat :=
  match d.fns.getD i none with
  | some s => fnVal s.res (s.args.getD 0 .bool) (env.getD i 0) args
  | none => 0

def orElse3 (a b : Option Bool) : Option Bool :=
  match a, b with
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def andAlso3 (a b : Option Bool) : Option Bool :=
  match a, b with
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

/-- How far a quantifier over a variable without a readable bound is sampled. -/
def sampled : Ty → Array Rat
  | .nat => (Array.range 13).map fun (n : Nat) => ((n : Int) : Rat)
  | .int => (Array.range 13).map fun (n : Nat) => ((n : Int) - 6 : Int)
  | .rat | .real => #[0, 1, -1, 2, -2, 1/2, -1/2, 3, 10, 1/10]
  | .bool | .prop => #[0, 1]

mutual
partial def Tm.eval (d : Defs) (env : Array Rat) : Tm → Option Val
  | .lit v => some (.num v)
  | .var i => env[i]?.map .num
  | .un o ty a => do (← a.eval d env).un o ty
  | .bin o ty a b => do (← a.eval d env).bin o ty (← b.eval d env)
  | .ite c a b => do if ← c.eval d env then a.eval d env else b.eval d env
  | .app f args => do return .num (d.fn env f (← args.mapM fun a => do (← a.eval d env).num?))
  | .code k vars =>
    if vars.all (· < env.size) then
      d.codes[k]?.map fun c => .num (c env ((Array.range d.fns.size).map fun i => d.fn env i))
    else none
  | .unknown => none

partial def Fm.eval (d : Defs) (env : Array Rat) : Fm → Option Bool
  | .lit b => some b
  | .cmp c ty a b => do (← a.eval d env).cmp c ty (← b.eval d env)
  | .and a b =>
    match a.eval d env with
    | some false => some false
    | x => andAlso3 x (b.eval d env)
  | .or a b =>
    match a.eval d env with
    | some true => some true
    | x => orElse3 x (b.eval d env)
  | .imp a b =>
    match a.eval d env with
    | some false => some true
    | x => orElse3 (x.map (!·)) (b.eval d env)
  | .iff a b => do return (← a.eval d env) == (← b.eval d env)
  | .not a => (a.eval d env).map (!·)
  | .all i ty body => quant i ty body env true
  | .ex i ty body => quant i ty body env false
  | .tm a => do return (← (← a.eval d env).num?) != 0
  | .unknown => none
where
  /-- Every value counts when there are few enough; else a sample can only settle a quantifier one way. -/
  quant (i : Nat) (ty : Ty) (body : Fm) (env : Array Rat) (all : Bool) : Option Bool := Id.run do
    let env := if env.size ≤ i then env ++ Array.replicate (i + 1 - env.size) 0 else env
    let bound? := if ty == .nat then upper i env body all else none
    let (values, complete) : Array Rat × Bool := match bound? with
      | some n =>
        if n ≤ 200 then ((Array.range (n + 1)).map fun (n : Nat) => ((n : Int) : Rat), true) else (sampled ty, false)
      | none => (sampled ty, ty == .bool || ty == .prop)
    let mut unknown := !complete
    for v in values do
      match body.eval d (env.set! i v) with
      | some b => if b != all then return some b
      | none => unknown := true
    return if unknown then none else some all
  /-- A bound on variable `i` that the guard of a bounded quantifier states. -/
  upper (i : Nat) (env : Array Rat) (f : Fm) (all : Bool) : Option Nat :=
    let nat (t : Tm) : Option Nat := do
      let v ← (← t.eval d env).num?
      if v ≥ 0 then some v.floor.toNat else some 0
    let rec guard : Fm → Option Nat
      | .cmp .lt _ (.var j) e | .cmp .le _ (.var j) e => if j == i && !(e.mentions i) then nat e else none
      | .and a b => guard a <|> guard b
      | _ => none
    match f, all with
    | .imp g rest, true => guard g <|> upper i env rest all
    | .all _ _ rest, true => if rest.closedGuard then upper i env rest all else none
    | f, false => guard f
    | _, _ => none

/-- Whether variable `i` occurs. -/
partial def Tm.mentions (i : Nat) : Tm → Bool
  | .lit _ | .unknown => false
  | .var j => i == j
  | .un _ _ a => a.mentions i
  | .bin _ _ a b => a.mentions i || b.mentions i
  | .ite c a b => c.mentions i || a.mentions i || b.mentions i
  | .app f args => f == i || args.any (·.mentions i)
  | .code _ vars => vars.contains i

partial def Fm.mentions (i : Nat) : Fm → Bool
  | .lit _ | .unknown => false
  | .cmp _ _ a b => a.mentions i || b.mentions i
  | .and a b | .or a b | .imp a b | .iff a b => a.mentions i || b.mentions i
  | .not a => a.mentions i
  | .all _ _ b | .ex _ _ b => b.mentions i
  | .tm a => a.mentions i

/-- Whether compiled code or a function variable reads variable `i`. -/
partial def Tm.runs (i : Nat) : Tm → Bool
  | .lit _ | .unknown | .var _ => false
  | .un _ _ a => a.runs i
  | .bin _ _ a b => a.runs i || b.runs i
  | .ite c a b => c.runs i || a.runs i || b.runs i
  | .app f args => f == i || args.any (·.mentions i)
  | .code _ vars => vars.contains i

partial def Fm.runs (i : Nat) : Fm → Bool
  | .lit _ | .unknown => false
  | .cmp _ _ a b => a.runs i || b.runs i
  | .and a b | .or a b | .imp a b | .iff a b => a.runs i || b.runs i
  | .not a => a.runs i
  -- Not a function of the file, but too slow to look for a root in.
  | .all _ _ b | .ex _ _ b => b.mentions i
  | .tm a => a.runs i

partial def Tm.hasUnknown : Tm → Bool
  | .unknown => true
  | .lit _ | .var _ | .code _ _ => false
  | .un _ _ a => a.hasUnknown
  | .bin _ _ a b => a.hasUnknown || b.hasUnknown
  | .ite c a b => c.hasUnknown || a.hasUnknown || b.hasUnknown
  | .app _ args => args.any (·.hasUnknown)

partial def Fm.hasUnknown : Fm → Bool
  | .unknown => true
  | .lit _ => false
  | .cmp _ _ a b => a.hasUnknown || b.hasUnknown
  | .and a b | .or a b | .imp a b | .iff a b => a.hasUnknown || b.hasUnknown
  | .not a | .all _ _ a | .ex _ _ a => a.hasUnknown
  | .tm a => a.hasUnknown

/-- Not worth looking under a second quantifier. -/
partial def Fm.closedGuard : Fm → Bool
  | _ => false
end

/-- Whether the term is `c * x + d` in variable `x`, whatever the value of `x`: an equation between two of these has one
solution, or does not depend on `x`. Not so for `x - 10` over `Nat`, `max x 5` or `|x|`. -/
partial def Tm.affine (i : Nat) (t : Tm) : Bool :=
  !t.mentions i || match t with
    | .var _ => true
    | .un .neg _ a => a.affine i
    | .bin .add _ a b => a.affine i && b.affine i
    | .bin .sub ty a b => ty != .nat && a.affine i && b.affine i
    | .bin .mul _ a b => (a.affine i && !b.mentions i) || (!a.mentions i && b.affine i)
    | .bin .div ty a b => (ty == .rat || ty == .real) && a.affine i && !b.mentions i
    | _ => false

mutual
/-- The numbers of a term, with those that a part of it without variables comes to, as `-50`, `0.15` and `3 / 20`; and
whether it has no variables itself. -/
partial def Tm.numbers (d : Defs) (t : Tm) : Array Rat × Bool :=
  let (parts, closed) : Array Rat × Bool := match t with
    | .lit _ => (#[], true)
    | .un _ _ a => a.numbers d
    | .bin _ _ a b => let (x, c) := a.numbers d; let (y, c') := b.numbers d; (x ++ y, c && c')
    | .ite c a b => (c.numbers d ++ (a.numbers d).1 ++ (b.numbers d).1, false)
    | .app _ args => (args.foldl (init := #[]) fun out a => out ++ (a.numbers d).1, false)
    | _ => (#[], false)
  match (if closed then t.eval d #[] else none) with
  | some (.num v) => (#[v] ++ parts, closed)
  | _ => (parts, closed)

partial def Fm.numbers (d : Defs) : Fm → Array Rat
  | .lit _ | .unknown => #[]
  | .cmp _ _ a b => (a.numbers d).1 ++ (b.numbers d).1
  | .and a b | .or a b | .imp a b | .iff a b => a.numbers d ++ b.numbers d
  | .not a | .all _ _ a | .ex _ _ a => a.numbers d
  | .tm a => (a.numbers d).1
end

mutual
/-- How far the formula is from being `want` at these values: 0 when it is. For the local search. -/
partial def Fm.miss (d : Defs) (env : Array Rat) (want : Bool) (f : Fm) : Option Rat :=
  match f with
  | .cmp c ty a b => do
    let x ← (← a.eval d env).num?
    let y ← (← b.eval d env).num?
    if (← evalCmp c ty x y) == want then return 0
    match c, want with
    | .le, _ | .lt, _ => return (if x < y then y - x else x - y) + mkRat 1 1048576
    | .eq, true => return if x < y then y - x else x - y
    | _, _ => return 1
  | .and a b => if want then both a true b true else either a false b false
  | .or a b => if want then either a true b true else both a false b false
  | .imp a b => if want then either a false b true else both a true b false
  | .not a => a.miss d env !want
  | f => do return if (← f.eval d env) == want then 0 else 1
where
  both (a : Fm) (x : Bool) (b : Fm) (y : Bool) : Option Rat := do
    return (← a.miss d env x) + (← b.miss d env y)
  either (a : Fm) (x : Bool) (b : Fm) (y : Bool) : Option Rat :=
    match a.miss d env x, b.miss d env y with
    | some u, some v => some (if u ≤ v then u else v)
    | u, v => u <|> v
end

/-! ## Reading Lean expressions -/

structure Var where
  fvar : FVarId
  name : String
  ty   : Ty
  fn?  : Option FnSig := none
  /-- Bound by a quantifier: not one to choose a value for. -/
  bound : Bool := false
  /-- A term that cannot be read, taken for any number. -/
  atom? : Option Expr := none

instance : Inhabited Var := ⟨{ fvar := ⟨.anonymous⟩, name := "", ty := .nat }⟩

structure ReadState where
  vars     : Array Var := #[]
  codes    : Array Code := #[]
  cache    : Std.HashMap Expr (Option (Nat × Array Nat)) := {}
  /-- Terms that needed more than their own shape: unfolded, compiled, or atoms. -/
  terms    : Std.HashMap Expr Tm := {}
  /-- Whether the last formula needed a definition unfolded, or is an order relation not written as one. -/
  unfolded : Bool := false
  fuel     : Nat := 400
  /-- Whether functions of the file may be run. One that does not end or needs too much memory takes the process with
  it. -/
  runCode  : Bool := true

abbrev ReadM := StateRefT ReadState MetaM

def tyOf? (type : Expr) : MetaM (Option Ty) := do
  let t ← whnfR type
  if t.isProp then return some .prop
  match t with
  | .const ``Nat _ => return some .nat
  | .const ``Int _ => return some .int
  | .const ``Bool _ => return some .bool
  | .const n _ => return if n == `Rat then some .rat else if n == `Real then some .real else none
  | _ => return none

def sigOf? (type : Expr) : MetaM (Option FnSig) := do
  let mut t ← whnfR type
  let mut args := #[]
  while t.isForall do
    if t.bindingBody!.hasLooseBVars then return none
    let some a ← tyOf? t.bindingDomain! | return none
    args := args.push a
    t ← whnfR t.bindingBody!
  let some res ← tyOf? t | return none
  return if args.isEmpty then none else some { args, res }

unsafe def evalCodeImpl (type value : Expr) : MetaM Code := evalExpr Code type value (safety := .unsafe)

@[implemented_by evalCodeImpl]
opaque evalCode (type value : Expr) : MetaM Code

private def ratOfInt (i : Expr) : Expr := mkApp (mkConst `Rat.ofInt) i

private def encode (ty : Ty) (e : Expr) : MetaM Expr := do
  match ty with
  | .nat => return ratOfInt (mkApp (mkConst ``Int.ofNat) e)
  | .int => return ratOfInt e
  | .rat => return e
  | .bool => return ratOfInt (← mkAppM ``cond #[e, toExpr (1 : Int), toExpr (0 : Int)])
  | .prop =>
    let b ← mkAppOptM ``Decidable.decide #[some e, none]
    return ratOfInt (← mkAppM ``cond #[b, toExpr (1 : Int), toExpr (0 : Int)])
  | .real => throwError "real numbers cannot be computed with"

private def decode (ty : Ty) (e : Expr) : MetaM Expr := do
  let num := mkApp (mkConst `Rat.num) e
  let nat := mkApp (mkConst ``Int.toNat) num
  let bool := mkApp2 (mkConst ``Nat.beq) nat (toExpr (1 : Nat))
  match ty with
  | .nat => return nat
  | .int => return num
  | .rat => return e
  | .bool => return bool
  | .prop => mkEq bool (toExpr true)
  | .real => throwError "real numbers cannot be computed with"

/-- Compile `e`, of type `ty`, as a function of the variables, when it only depends on ones that can be computed
with. -/
def compile? (e : Expr) (ty : Ty) : ReadM (Option (Nat × Array Nat)) := do
  unless (← get).runCode do return none
  if let some r := (← get).cache[e]? then return r
  let result ← go
  modify fun s => { s with cache := s.cache.insert e result }
  return result
where
  go : ReadM (Option (Nat × Array Nat)) := do
    if ty == .real || e.hasExprMVar || !(← getEnv).contains `Rat.ofInt then return none
    let vars := (← get).vars
    let used ← (Lean.collectFVars {} e).addDependencies
    let fvars ← sortFVarIds used.fvarIds
    let mut idx := #[]
    for f in fvars do
      if let some i := vars.findIdx? (·.fvar == f) then
        if vars[i]!.ty == .real || vars[i]!.fn?.any (fun s => s.res == .real || s.args.contains .real) then return none
        idx := idx.push i
      else unless ← isProp (← f.getType) do
        if (← f.getDecl).isLet then continue
        return none
    let rat := mkConst `Rat
    let ratArray := mkApp (mkConst ``Array [.zero]) rat
    let fnType ← mkArrow ratArray rat
    let fnArray := mkApp (mkConst ``Array [.zero]) fnType
    let compiled : ReadM (Option (Nat × Array Nat)) := do
      let value ← withLocalDeclD `xs ratArray fun xs => withLocalDeclD `fs fnArray fun fs => do
        let zero := ratOfInt (toExpr (0 : Int))
        let mut from_ : Array Expr := #[]
        let mut to_ : Array Expr := #[]
        for f in fvars do
          let new ← match vars.findIdx? (·.fvar == f) with
            | some i =>
              match vars[i]!.fn? with
              | none => decode vars[i]!.ty (mkAppN (mkConst ``Array.getD [.zero]) #[rat, xs, toExpr i, zero])
              | some _ =>
                let g := mkAppN (mkConst ``Array.getD [.zero]) #[fnType, fs, toExpr i, .lam `x ratArray zero .default]
                forallTelescopeReducing (← f.getType) fun ys res => do
                  let mut args := mkApp (mkConst ``Array.empty [.zero]) rat
                  for y in ys do
                    let some t ← tyOf? (← inferType y) | throwError "not a number"
                    args := mkApp3 (mkConst ``Array.push [.zero]) rat args (← encode t y)
                  let some t ← tyOf? res | throwError "not a number"
                  mkLambdaFVars ys (← decode t (mkApp g args))
            | none =>
              match ← f.getValue? with
              | some v => pure (v.replaceFVars from_ to_)
              | none => pure (mkApp (mkConst ``lcProof) ((← f.getType).replaceFVars from_ to_))
          from_ := from_.push (.fvar f)
          to_ := to_.push new
        mkLambdaFVars #[xs, fs] (← encode ty (e.replaceFVars from_ to_))
      let code ← withOptions (fun o => o.setBool `compiler.extract_closed false) <|
        evalCode (← mkArrow ratArray (← mkArrow fnArray rat)) (← instantiateMVars value)
      modify fun s => { s with codes := s.codes.push code }
      return some ((← get).codes.size - 1, idx)
    -- Also when it runs out of depth or heartbeats, which `catch` lets through.
    tryCatchRuntimeEx compiled fun _ => return none

/-- One step of unfolding: a definition, a projection of an instance, or a match. -/
def unfoldStep? (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfCore e
  if e' != e then return some e'
  if let some e' ← withTransparency .instances <| unfoldDefinition? e then return some e'
  if let some e' ← unfoldDefinition? e then return some e'
  return none

def spend : ReadM Bool :=
  modifyGet fun s => (s.fuel > 0, { s with fuel := s.fuel - 1 })

def addBound (x : Expr) (ty : Ty) (name : Name) : ReadM Nat :=
  modifyGet fun s =>
    (s.vars.size, { s with vars := s.vars.push { fvar := x.fvarId!, name := name.toString, ty, bound := true } })

/-- Relations that `omega` and `linarith` do not read, as the ones they do. -/
def plainRelation? (e : Expr) : MetaM (Option Expr) := do
  match e.getAppFnArgs with
  | (``Nat.le, #[a, b]) | (``Int.le, #[a, b]) => return some (← mkAppM ``LE.le #[a, b])
  | (``Nat.lt, #[a, b]) | (``Int.lt, #[a, b]) => return some (← mkAppM ``LT.lt #[a, b])
  | (``Membership.mem, #[_, _, _, s, x]) =>
    let le a b := mkAppM ``LE.le #[a, b]
    let lt a b := mkAppM ``LT.lt #[a, b]
    match s.getAppFnArgs with
    | (`Set.Icc, #[_, _, a, b]) => return some (mkAnd (← le a x) (← le x b))
    | (`Set.Ico, #[_, _, a, b]) => return some (mkAnd (← le a x) (← lt x b))
    | (`Set.Ioc, #[_, _, a, b]) => return some (mkAnd (← lt a x) (← le x b))
    | (`Set.Ioo, #[_, _, a, b]) => return some (mkAnd (← lt a x) (← lt x b))
    | (`Set.Ici, #[_, _, a]) => return some (← le a x)
    | (`Set.Iic, #[_, _, a]) => return some (← le x a)
    | (`Set.Ioi, #[_, _, a]) => return some (← lt a x)
    | (`Set.Iio, #[_, _, a]) => return some (← lt x a)
    | _ => return none
  | _ => return none

/-- Operations by name, with their number of arguments; the operands are the last ones. -/
def binaries : List (Bin × Name × Nat) := [
  (.add, ``HAdd.hAdd, 6), (.add, ``Nat.add, 2), (.add, ``Int.add, 2),
  (.sub, ``HSub.hSub, 6), (.sub, ``Nat.sub, 2), (.sub, ``Int.sub, 2),
  (.mul, ``HMul.hMul, 6), (.mul, ``Nat.mul, 2), (.mul, ``Int.mul, 2),
  (.div, ``HDiv.hDiv, 6), (.div, ``Nat.div, 2), (.mod, ``HMod.hMod, 6), (.mod, ``Nat.mod, 2),
  (.pow, ``HPow.hPow, 6), (.pow, ``Nat.pow, 2), (.min, ``Min.min, 4), (.max, ``Max.max, 4)]

def unaries : List (Un × Name) := [
  (.neg, ``Neg.neg), (.neg, ``Int.neg), (.inv, ``Inv.inv), (.toNat, ``Int.toNat), (.abs, ``Int.natAbs), (.abs, `abs),
  (.floor, `Int.floor), (.ceil, `Int.ceil), (.natFloor, `Nat.floor), (.natCeil, `Nat.ceil), (.sqrt, `Real.sqrt)]

/-- Functions that keep the number. -/
def casts : List Name := [``Nat.cast, ``IntCast.intCast, ``NatCast.natCast, `Int.cast, `Rat.cast, ``Int.ofNat, ``id]

mutual
partial def readTm (e : Expr) : ReadM Tm := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  unless ← spend do return .unknown
  if let .fvar f := e then
    if let some i := (← get).vars.findIdx? (·.fvar == f) then return .var i
    if let some v ← f.getValue? then return ← readTm v
    return .unknown
  if let .letE _ _ v b _ := e then return ← readTm (b.instantiate1 v)
  if let .lit (.natVal n) := e then return .lit (n : Int)
  let some ty ← tyOf? (← inferType e) | return .unknown
  if ty == .prop then
    match ← readFm e with
    | .unknown => return .unknown
    | f => return .ite f (.lit 1) (.lit 0)
  let args := e.getAppArgs
  let arg (i : Nat) : Expr := args.getD i e
  let last := arg (args.size - 1)
  let numeric (a : Expr) : ReadM Bool := return (← tyOf? (← inferType a)).any (· != .prop)
  let .const fn _ := e.getAppFn
    | if let .fvar f := e.getAppFn then
        if let some i := (← get).vars.findIdx? (·.fvar == f) then
          if let some sig := (← get).vars[i]!.fn? then
            if sig.args.size == args.size then return .app i (← args.mapM readTm)
      return ← other e ty
  if let some (o, _) := binaries.find? fun (_, n, size) => n == fn && size == args.size then
    return .bin o ty (← readTm (arg (args.size - 2))) (← readTm last)
  if let some (o, _) := unaries.find? fun (_, n) => n == fn then
    if ← numeric last then return .un o ty (← readTm last)
  if casts.contains fn then
    return ← if ← numeric last then readTm last else atom e ty
  if fn == ``OfNat.ofNat && args.size == 3 then
    if let .lit (.natVal n) := arg 1 then return .lit (n : Int)
  if fn == ``OfScientific.ofScientific && args.size == 5 then
    if let (some m, some k) := ((arg 2).rawNatLit?, (arg 4).rawNatLit?) then
      let p : Nat := 10 ^ k
      return .lit (if (arg 3).isConstOf ``Bool.true then mkRat m p else ((m * p : Nat) : Int))
  if fn == ``Bool.true then return .lit 1
  if fn == ``Bool.false then return .lit 0
  if fn == ``Nat.succ then return .bin .add .nat (← readTm last) (.lit 1)
  if fn == ``Nat.pred then return .bin .sub .nat (← readTm last) (.lit 1)
  if fn == ``ite && args.size == 5 then return .ite (← readFm (arg 1)) (← readTm (arg 3)) (← readTm last)
  if fn == ``cond && args.size == 4 then return .ite (.tm (← readTm (arg 1))) (← readTm (arg 2)) (← readTm last)
  if fn == ``Decidable.decide && args.size == 2 then return .ite (← readFm (arg 0)) (.lit 1) (.lit 0)
  other e ty
where
  other (e : Expr) (ty : Ty) : ReadM Tm := do
    if let some t := (← get).terms[e]? then return t
    let t ← outside e ty
    modify fun s => { s with terms := s.terms.insert e t }
    return t
  outside (e : Expr) (ty : Ty) : ReadM Tm := do
    -- A definition that is a formula is read as one: its numbers have a limit, those of compiled code do not.
    let before ← get
    if let some e' ← unfoldStep? e then
      modify fun s => { s with fuel := min s.fuel 60 }
      let t ← readTm e'
      let after ← get
      modify fun s => { s with fuel := before.fuel - min before.fuel (min before.fuel 60 - s.fuel) }
      if after.vars.size == before.vars.size && after.codes.size == before.codes.size && !t.hasUnknown then return t
      set { before with fuel := (← get).fuel }
    if let some (k, vars) ← compile? e ty then return .code k vars
    atom e ty
  atom (e : Expr) (ty : Ty) : ReadM Tm := do
    if ty == .prop then return .unknown
    if let some i := (← get).vars.findIdx? (·.atom? == some e) then return .var i
    -- Under a quantifier the term changes with the bound variable.
    if (← get).vars.any fun v => v.bound && e.containsFVar v.fvar then return .unknown
    let name := toString (← ppExpr e)
    modifyGet fun s =>
      (.var s.vars.size, { s with vars := s.vars.push { fvar := ⟨.anonymous⟩, name, ty, atom? := some e } })

partial def readFm (e : Expr) : ReadM Fm := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  unless ← spend do return .unknown
  if let .letE _ _ v b _ := e then return ← readFm (b.instantiate1 v)
  if let .forallE n d b _ := e then
    if !b.hasLooseBVars && (← isProp d) then return .imp (← readFm d) (← readFm b)
    if ← isProp d then
      let p ← readFm d
      return ← withLocalDeclD n d fun h => return .imp p (← readFm (b.instantiate1 h))
    let some ty ← tyOf? d | return .unknown
    return ← withLocalDeclD n d fun x => do
      let i ← addBound x ty n
      return .all i ty (← readFm (b.instantiate1 x))
  let rel (c : Cmp) (a b : Expr) : ReadM Fm := do
    let some ty ← tyOf? (← inferType a) | other e
    if ty == .prop then return .iff (← readFm a) (← readFm b)
    return .cmp c ty (← readTm a) (← readTm b)
  if let some e' ← plainRelation? e then
    let f ← readFm e'
    modify fun s => { s with unfolded := true }
    return f
  match e.getAppFnArgs with
  | (``True, _) => return .lit true
  | (``False, _) => return .lit false
  | (``And, #[a, b]) => return .and (← readFm a) (← readFm b)
  | (``Or, #[a, b]) => return .or (← readFm a) (← readFm b)
  | (``Not, #[a]) => return .not (← readFm a)
  | (``Iff, #[a, b]) => return .iff (← readFm a) (← readFm b)
  | (``Eq, #[_, a, b]) => rel .eq a b
  | (``Ne, #[_, a, b]) => return .not (← rel .eq a b)
  | (``LE.le, #[_, _, a, b]) | (``GE.ge, #[_, _, b, a]) => rel .le a b
  | (``LT.lt, #[_, _, a, b]) | (``GT.gt, #[_, _, b, a]) => rel .lt a b
  | (``Dvd.dvd, #[_, _, a, b]) => rel .dvd a b
  | (``Exists, #[d, p]) =>
    let some ty ← tyOf? d | return .unknown
    let name := if let .lam n _ _ _ := p then n else `x
    withLocalDeclD name d fun x => do
      let i ← addBound x ty name
      return .ex i ty (← readFm (p.beta #[x]))
  | (`Fact, #[p]) => readFm p
  | (``NeZero, #[_, _, n]) => return .not (.cmp .eq .rat (← readTm n) (.lit 0))
  | _ =>
    if let .fvar f := e then
      if let some i := (← get).vars.findIdx? (·.fvar == f) then return .tm (.var i)
    if let .fvar f := e.getAppFn then
      if (← get).vars.any (·.fvar == f) then return .tm (← readTm' e)
    other e
where
  readTm' (e : Expr) : ReadM Tm := do
    let args := e.getAppArgs
    let some i := (← get).vars.findIdx? (·.fvar == e.getAppFn.fvarId!) | return .unknown
    let some sig := (← get).vars[i]!.fn? | return .unknown
    if sig.args.size != args.size then return .unknown
    return .app i (← args.mapM readTm)
  other (e : Expr) : ReadM Fm := do
    if let some (k, vars) ← compile? e .prop then return .tm (.code k vars)
    if let some e' ← unfoldStep? e then
      let f ← readFm e'
      modify fun s => { s with unfolded := true }
      return f
    return .unknown
end

/-! ## The search -/

partial def conjuncts : Fm → Array Fm
  | .and a b => conjuncts a ++ conjuncts b
  | f => #[f]

/-- An equation, or the two sides of an inequality, to solve for one variable. -/
structure Eqn where
  lhs    : Tm
  rhs    : Tm
  /-- Both sides are affine in the variable, so that a solution is the only one. -/
  affine : Bool

def Eqn.of (i : Nat) (a b : Tm) : Eqn := { lhs := a, rhs := b, affine := a.affine i && b.affine i }

structure Step where
  var    : Nat
  /-- Equations that give the variable its value once the ones before it have theirs. -/
  solve  : Array Eqn := #[]
  /-- The sides of inequalities that bound it then: the values around the bound are the first to try. -/
  bounds : Array Eqn := #[]
  /-- A function of the file reads it: larger values than `maxInput` may take forever, or all memory. -/
  input  : Bool := false
  /-- Hypotheses to check from here on, and whether the goal can be. -/
  checks : Array Fm := #[]
  goal   : Bool := false
  deriving Inhabited

/-- The largest value that functions of the file are run on. -/
def maxInput : Rat := 100000

structure Problem where
  defs     : Defs
  tys      : Array Ty
  /-- The number of variables, with those that quantifiers bind. -/
  size     : Nat
  hyps     : Array Fm
  goal     : Fm
  literals : Array Rat
  hasCode  : Bool

/-- Solutions for variable `i`, exact ones only. For an equation that is not affine they are the ones that a straight
line through nearby points gives, such as 5 and -5 for `|x| = 5`, and there may be others. -/
def Eqn.roots (p : Problem) (env : Array Rat) (i : Nat) (q : Eqn) : Array Rat := Id.run do
  let diff (v : Rat) : Option Rat := do
    let env := env.set! i v
    return (← (← q.lhs.eval p.defs env).num?) - (← (← q.rhs.eval p.defs env).num?)
  let line (v : Rat) : Option Rat := do
    let d0 ← diff v
    let d1 ← diff (v + 1)
    if d1 == d0 then none else some (v - d0 / (d1 - d0))
  if q.affine then return (line 0).toArray
  -- A function of the file may take forever at the values below.
  if q.lhs.runs i || q.rhs.runs i then return #[]
  let ty := p.tys[i]!
  let mut out := #[]
  -- Near 0, far from it, and at the numbers of the statement: `900 - x` over `Nat` is flat from 900 on.
  let signed : Array Rat := if ty == .nat then #[] else #[-1000, -2]
  for v in #[0, 1000] ++ signed ++ p.literals do
    if ty == .nat && v < 0 then continue
    if let some r := line v then
      if !out.contains r && diff r == some 0 then out := out.push r
  return out

/-- The order to choose values in: a variable that an equation fixes at once, else the one that completes most, but
not one that an equation could give later (`η` in `s ^ 3 = η`) while there is another. -/
def plan (p : Problem) (free : Array Nat) : Array Step := Id.run do
  let ones := Array.replicate p.size (2 : Rat)
  let given := free.filter fun i => p.hyps.any fun f =>
    match f with
    | .cmp .eq _ a b => f.mentions i && free.any (fun j => j != i && f.mentions j) && a.affine i && b.affine i &&
      !((Eqn.of i a b).roots p ones i).isEmpty
    | _ => false
  let mut left := free
  let mut steps : Array Step := #[]
  let known (left : Array Nat) (f : Fm) : Nat := (left.filter fun i => f.mentions i).size
  let mut todo := p.hyps
  let mut goalDone := false
  while !left.isEmpty do
    let solvable (i : Nat) : Array Eqn := todo.filterMap fun f =>
      match f with
      | .cmp .eq _ a b => if f.mentions i && known left f == 1 then some (.of i a b) else none
      | _ => none
    let bounds (i : Nat) : Array Eqn := (todo.push p.goal).filterMap fun f =>
      match f with
      | .cmp .le _ a b | .cmp .lt _ a b | .not (.cmp _ _ a b) =>
        if f.mentions i && known left f == 1 then some (.of i a b) else none
      | _ => none
    let mut best := left[0]!
    let mut bestScore : Nat × Nat := (0, 0)
    for i in left do
      let eqs := (solvable i).size
      let near := (todo.push p.goal).foldl (init := 0) fun n f =>
        if f.mentions i then n + 1000 / ((known left f) * (known left f)) else n
      let near := if given.contains i then near else near + 1000000
      let score := (eqs, near)
      if score.1 > bestScore.1 || (score.1 == bestScore.1 && score.2 > bestScore.2) then
        best := i
        bestScore := score
    let solve := solvable best
    let near := bounds best
    left := left.erase best
    let (ready, rest) := todo.partition fun f => known left f == 0
    todo := rest
    let goal := !goalDone && known left p.goal == 0
    goalDone := goalDone || goal
    let input := p.hasCode && (p.goal.runs best || p.hyps.any (·.runs best))
    steps := steps.push { var := best, solve, bounds := near, input, checks := ready, goal }
  return steps

/-- Whether `v` belongs to `ty`. -/
def Ty.has (ty : Ty) (v : Rat) : Bool :=
  match ty with
  | .nat => v.den == 1 && v ≥ 0
  | .int => v.den == 1
  | .rat | .real => true
  | .bool | .prop => v == 0 || v == 1

def natRange (n : Nat) : Array Rat := (Array.range (n + 1)).map fun (k : Nat) => ((k : Int) : Rat)

/-- The values to try for a variable in `round`; small numbers first, and those around the numbers in the goal. -/
def pool (ty : Ty) (round : Nat) (few : Bool) (literals : Array Rat) : Array Rat := Id.run do
  let near := literals.foldl (init := #[]) fun out c => out ++ #[c, c + 1, c - 1]
  -- For `x ^ 2 = 0.0225`, and the other sign of everything.
  let roots := literals.filterMap fun c => if c ≤ 0 then none else ratSqrt c
  let near := if ty == .nat then near ++ roots else (near ++ roots) ++ (near ++ roots).map (- ·)
  let upTo : Nat := if few then #[12, 60, 400].getD round 2000 else #[3, 7, 16].getD round 40
  let base : Array Rat := match ty with
    | .nat => natRange upTo ++ (if round == 0 then literals else near)
    | .int => (natRange (upTo / 2)).foldl (init := #[]) (fun out v => if v == 0 then #[0] else out ++ #[v, -v]) ++
        (if round == 0 then literals else near)
    | .rat | .real =>
      let some_ : Array Rat := #[0, 1, -1, 2, 1/2, -2, -1/2]
      let more : Array Rat := #[3, 1/3, -3, 4, 1/4, 10, 1/10, -10, 3/2, -1/3, 2/3, 100, 1/100]
      let fine := (Array.range 41).map fun (k : Nat) => mkRat ((k : Int) - 20) 4
      let inv := literals.map ratInv
      if round == 0 then some_ ++ literals ++ inv else if round == 1 then some_ ++ more ++ near ++ inv
      else some_ ++ more ++ near ++ inv ++ fine
    | .bool | .prop => #[0, 1]
  let mut out := #[]
  for v in base do
    if ty.has v && !out.contains v then out := out.push v
  return out

structure Budget where
  deadline : Nat
  /-- Values chosen so far, in all, and the limit for the current run. -/
  tried    : IO.Ref Nat
  limit    : Nat
  /-- Whether there were values at which the goal could not be computed. -/
  undecided : IO.Ref Bool

/-- Depth-first search: `true` as soon as all steps have a value; `env` then holds them. -/
partial def dfs (p : Problem) (steps : Array Step) (pools : Array (Array Rat)) (needGoal : Bool) (b : Budget)
    (env : IO.Ref (Array Rat)) (k : Nat) : IO Bool := do
  let some s := steps[k]? | return true
  let ty := p.tys[s.var]!
  let mut values := pools[s.var]!
  let mut fixed := false
  for q in s.solve do
    unless fixed do
      let roots := q.roots p (← env.get) s.var
      fixed := q.affine && !roots.isEmpty
      values := if fixed then roots else roots ++ values
  unless fixed do
    let e ← env.get
    let mut near : Array Rat := #[]
    for q in s.bounds do
      for v in q.roots p e s.var do
        let v := if ty matches .rat | .real then v else v.floor
        near := near ++ #[v, v + 1, v - 1]
    -- After the small numbers, which make for answers that are easier to read.
    unless near.isEmpty do values := values.extract 0 6 ++ near ++ values.extract 6 values.size
  for v in values do
    unless ty.has v do continue
    if s.input && (v > maxInput || v < -maxInput) then
      b.undecided.set true
      continue
    let n ← b.tried.modifyGet fun n => (n + 1, n + 1)
    if n > b.limit then return false
    if n % 64 == 0 || p.hasCode then
      if (← IO.monoMsNow) > b.deadline then return false
    env.modify (·.set! s.var v)
    let e ← env.get
    unless s.checks.all (fun f => f.eval p.defs e != some false) do continue
    if s.goal && needGoal then
      match p.goal.eval p.defs e with
      | some false => pure ()
      | some true => continue
      | none => b.undecided.set true; continue
    if ← dfs p steps pools needGoal b env (k + 1) then return true
  return false

def shuffle (xs : Array Rat) (gen : StdGen) : Array Rat × StdGen := Id.run do
  let mut xs := xs
  let mut gen := gen
  for i in [0:xs.size] do
    let (j, g) := randNat gen i (xs.size - 1)
    gen := g
    xs := xs.swapIfInBounds i j
  return (xs, gen)

/-- Give the variables that an affine equation determines their value; `none` when it is not of their type. -/
def settle (p : Problem) (steps : Array Step) (env : Array Rat) : Option (Array Rat) := Id.run do
  let mut env := env
  for s in steps do
    if let some q := s.solve.find? (·.affine) then
      if let some v := (q.roots p env s.var)[0]? then
        unless p.tys[s.var]!.has v do return none
        env := env.set! s.var v
  return some env

/-- Walk downhill from several places towards values at which the hypotheses hold and the goal fails, for the narrow
gaps that fixed values step over, as `(x - 5/8)^2 < 1/1000`. The steps are halved down to 1/4096. -/
def descend (p : Problem) (steps : Array Step) (starts : Array (Array Rat)) (needGoal : Bool) (tried : IO.Ref Nat)
    (deadline : Nat) : IO (Option (Array Rat)) := do
  let moving := (steps.filter fun s => !s.solve.any (·.affine) && (p.defs.fns.getD s.var none).isNone).map (·.var)
  if moving.isEmpty || p.hasCode then return none
  let holds (e : Array Rat) : Bool :=
    p.hyps.all (fun f => f.eval p.defs e != some false) && (!needGoal || p.goal.eval p.defs e == some false)
  let score (e : Array Rat) : Option Rat := do
    let mut sum := 0
    for f in p.hyps do sum := sum + (f.miss p.defs e true).getD 0
    if needGoal then sum := sum + (← p.goal.miss p.defs e false)
    return sum
  /- The best of some moves, each a change to a few variables. -/
  let best (e : Array Rat) (now : Rat) (moves : Array (Array (Nat × Rat))) : IO (Option (Array Rat × Rat)) := do
    let mut out := none
    let mut least := now
    for m in moves do
      let e' := m.foldl (init := e) fun e (i, v) => e.set! i (e[i]! + v)
      unless m.all fun (i, _) => p.tys[i]!.has e'[i]! do continue
      tried.modify (· + 1)
      if let some e' := settle p steps e' then
        if let some v := score e' then
          if v < least then
            least := v
            out := some (e', v)
    return out
  for start in starts do
    let some e0 := settle p steps start | continue
    let some v0 := score e0 | continue
    let mut e := e0
    let mut now := v0
    let mut size : Rat := 1
    for _ in [0:200] do
      if now == 0 || (← IO.monoMsNow) > deadline then break
      let step (i : Nat) : Rat := match p.tys[i]! with
        | .rat | .real => size
        | .nat | .int => if size < 1 then 1 else size
        | .bool | .prop => if e[i]! == 0 then 1 else -1
      let single := moving.foldl (init := #[]) fun out i => out ++ #[#[(i, step i)], #[(i, -step i)]]
      let mut next ← best e now single
      if next.isNone && moving.size ≤ 5 then
        let mut double := #[]
        for i in moving do
          for j in moving do
            if i < j then
              for (a, b) in ([(1, 1), (1, -1), (-1, 1), (-1, -1)] : List (Rat × Rat)) do
                double := double.push #[(i, a * step i), (j, b * step j)]
        next ← best e now double
      match next with
      | some (e', v) => e := e'; now := v; size := size * 2
      | none =>
        size := size / 2
        if size < mkRat 1 4096 then break
    if holds e then
      -- The same with simpler numbers, when they do as well.
      for i in moving do
        if p.tys[i]! matches .rat | .real then
          for d in ([1, 2, 3, 4, 5, 6, 8, 10, 16, 20, 50, 100, 1000] : List Rat) do
            if e[i]!.den == 1 then break
            let low : Rat := ((e[i]! * d).floor : Int) / d
            let simple := #[low, low + 1 / d].filterMap fun v => settle p steps (e.set! i v)
            if let some e' := simple.find? holds then
              e := e'
              break
      return some e
    if (← IO.monoMsNow) > deadline then return none
  return none

structure Found where
  env?      : Option (Array Rat) := none
  tried     : Nat := 0
  /-- The largest number up to which every choice was tried, when that finished. -/
  complete? : Option Nat := none

/-- Growing ranges, each searched in full when it is small enough, then random restarts. -/
def search (p : Problem) (free : Array Nat) (needGoal : Bool) (deadline : Nat) : IO Found := do
  let steps := plan p free
  let tried ← IO.mkRef 0
  let env ← IO.mkRef (Array.replicate p.size (0 : Rat))
  let undecided ← IO.mkRef false
  let done (complete? : Option Nat) (hit : Bool) : IO Found := do
    let e ← env.get
    let complete? := if ← undecided.get then none else complete?
    return { env? := if hit then some e else none, tried := ← tried.get, complete? }
  -- Without a variable to choose, the statement is true or false as it stands.
  if steps.isEmpty then
    let e ← env.get
    let ok := p.hyps.all (fun f => f.eval p.defs e != some false) && (!needGoal || p.goal.eval p.defs e == some false)
    return ← done (some 0) ok
  let choices := (steps.filter (·.solve.isEmpty)).size
  let few := choices ≤ 1
  let poolsFor (round : Nat) : Array (Array Rat) := (Array.range p.size).map fun i =>
    match p.defs.fns.getD i none with
    | some _ => natRange (#[5, 14, 30].getD round 60)
    | none => pool (p.tys.getD i .prop) round few p.literals
  let mut complete? : Option Nat := none
  let mut gen := mkStdGen 20261230
  -- Before the larger ranges when there are fractions, whose gaps those do not close.
  let localAt := if free.any fun i => (p.tys[i]! matches .rat | .real) && (p.defs.fns.getD i none).isNone then 2 else 4
  for round in [0:5] do
    let t0 ← IO.monoMsNow
    if round == localAt then
      let mut starts := #[Array.replicate p.size (0 : Rat), Array.replicate p.size (1 : Rat)]
      let mut near := poolsFor 1
      for _ in [0:14] do
        for i in [0:near.size] do
          let (xs, g) := shuffle near[i]! gen
          gen := g
          near := near.set! i xs
        starts := starts.push (near.map (·.getD 0 0))
      if let some e ← descend p steps starts needGoal tried (t0 + (deadline - t0) / 2) then
        env.set e
        return ← done complete? true
    if round == 4 then break
    let n0 ← tried.get
    let pools := poolsFor round
    let limit := n0 + 60000
    let b : Budget := { deadline, tried, limit, undecided }
    if ← dfs p steps pools needGoal b env 0 then return ← done complete? true
    let n ← tried.get
    let t ← IO.monoMsNow
    if t > deadline then return ← done complete? false
    if n ≤ limit then
      complete? := some (if few then #[12, 60, 400].getD round 2000 else #[3, 7, 16].getD round 40)
    -- A function of the file that is slow on small numbers may not end on larger ones.
    if p.hasCode && t - t0 > 40 * (n - n0 + 1) then return ← done complete? false
    -- Restarts in another order: a run that hits its limit has only varied the last variables.
    if n > limit then
      for _ in [0:12] do
        let mut shuffled := pools
        for i in [0:pools.size] do
          let (xs, g) := shuffle pools[i]! gen
          gen := g
          shuffled := shuffled.set! i xs
        let b := { b with limit := (← tried.get) + 5000 }
        if ← dfs p steps shuffled needGoal b env 0 then return ← done complete? true
        if (← IO.monoMsNow) > deadline then return ← done complete? false
  return ← done complete? false

/-! ## Confirming with Lean -/

/-- `v` as a term of type `type`. -/
def valueExpr (type : Expr) (ty : Ty) (v : Rat) : MetaM Expr := do
  match ty with
  | .nat => return toExpr v.num.toNat
  | .bool => return toExpr (v == 1)
  | .prop => return mkConst (if v == 1 then ``True else ``False)
  | _ =>
    let n ← mkNumeral type v.num.natAbs
    let q ← if v.den == 1 then pure n else mkAppM ``HDiv.hDiv #[n, ← mkNumeral type v.den]
    if v.num < 0 then mkAppM ``Neg.neg #[q] else return q

mutual
/-- Whether a number too large to write down occurs at these values. -/
partial def Tm.hasBig (d : Defs) (env : Array Rat) (t : Tm) : Bool :=
  (t.eval d env matches some (.big ..)) || match t with
    | .un _ _ a => a.hasBig d env
    | .bin _ _ a b => a.hasBig d env || b.hasBig d env
    | .ite c a b => c.hasBig d env || a.hasBig d env || b.hasBig d env
    | _ => false

partial def Fm.hasBig (d : Defs) (env : Array Rat) : Fm → Bool
  | .cmp _ _ a b => a.hasBig d env || b.hasBig d env
  | .and a b | .or a b | .imp a b | .iff a b => a.hasBig d env || b.hasBig d env
  | .not a => a.hasBig d env
  | .tm a => a.hasBig d env
  | _ => false
end

/-- The arguments at which function variables are read at these values. -/
partial def Tm.calls (d : Defs) (env : Array Rat) : Tm → Array (Nat × Array Rat)
  | .lit _ | .var _ | .unknown | .code _ _ => #[]
  | .un _ _ a => a.calls d env
  | .bin _ _ a b => a.calls d env ++ b.calls d env
  | .ite _ a b => a.calls d env ++ b.calls d env
  | .app f args =>
    let inner := args.foldl (init := #[]) fun out a => out ++ a.calls d env
    match args.mapM fun a => a.eval d env >>= Val.num? with
    | some vs => inner.push (f, vs)
    | none => inner

partial def Fm.calls (d : Defs) (env : Array Rat) : Fm → Array (Nat × Array Rat)
  | .cmp _ _ a b => a.calls d env ++ b.calls d env
  | .and a b | .or a b | .imp a b | .iff a b => a.calls d env ++ b.calls d env
  | .not a => a.calls d env
  | .tm a => a.calls d env
  | _ => #[]

/-- Function variable `i` as a Lean function: constant, its first argument, or a table of the values that were read. -/
def fnExpr (type : Expr) (sig : FnSig) (seed : Rat) (calls : Array (Array Rat)) : MetaM Expr :=
  forallTelescopeReducing type fun xs res => do
    let value (v : Rat) := valueExpr res sig.res v
    let argTy := sig.args.getD 0 .bool
    if let some (q, b, c) := polynomial? sig.res argTy seed then
      if q == 0 && b == 0 then return ← mkLambdaFVars xs (← value c)
      let a := xs[0]!
      let mut sum? : Option Expr := none
      for (k, e) in [(q, ← mkAppM ``HMul.hMul #[a, a]), (b, a)] do
        if k != 0 then
          let t ← if k == 1 then pure e else mkAppM ``HMul.hMul #[← value k, e]
          sum? := some (← match sum? with | some s => mkAppM ``HAdd.hAdd #[s, t] | none => pure t)
      let sum := sum?.getD a
      return ← mkLambdaFVars xs (← if c == 0 then pure sum else mkAppM ``HAdd.hAdd #[sum, ← value c])
    if seed == 0 || seed == 1 then return ← mkLambdaFVars xs (← value seed)
    let mut body ← value 0
    for args in calls do
      let mut cond? : Option Expr := none
      for x in xs, t in sig.args, a in args do
        let eq ← mkEq x (← valueExpr (← inferType x) t a)
        cond? := some (match cond? with | some c => mkAnd c eq | none => eq)
      let cond := cond?.getD (mkConst ``True)
      let v ← value (fnVal sig.res (sig.args.getD 0 .bool) seed args)
      if sig.args.contains .prop then throwError "no table over this type"
      body ← mkAppM ``ite #[cond, v, body]
    mkLambdaFVars xs body

def closers (unfold : Array Name) (big : Bool) : Array String :=
  let names := ", ".intercalate (unfold.toList.map toString)
  -- Without a tactic that would compute the numbers: `x < 2 ^ 200 ≤ 2 ^ k`.
  if big then
    -- By the equation of a definition: a step by `rfl` would have the kernel compute both sides.
    let first := String.join (unfold.toList.map fun n => s!"(try rw [{n}]); ")
    let step (goal : String) := s!"({first}{goal} (Nat.pow_le_pow_right (by decide) (by first | decide | omega)))"
    #["omega", step "exact Nat.lt_of_lt_of_le (m := 2 ^ 200) (by decide)",
      step "exact Nat.le_trans (m := 2 ^ 200) (by decide)",
      step "exact Nat.not_lt_of_le <| Nat.le_trans (m := 2 ^ 200) (by decide)",
      step "exact Nat.not_le_of_lt <| Nat.lt_of_lt_of_le (m := 2 ^ 200) (by decide)"]
  else
  #["decide", "omega", "(intros; omega)", "norm_num"] ++
    (if unfold.isEmpty then #[] else #[s!"simp [{names}]", s!"norm_num [{names}]"]) ++
    #["decide +kernel", "simp", "norm_num [abs_of_neg, abs_of_pos, abs_of_nonneg]", "positivity",
      "(intros; positivity)", "(intros; split_ifs <;> norm_num)", "(intros; split <;> simp_all)"]

/-- A proof of `prop` by the first closing tactic that finds one. -/
def proveBy? (prop : Expr) (tactics : Array String) : MetaM (Option Expr) := do
  for t in tactics do
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic t | continue
    let saved ← saveState
    let attempt : MetaM (Option Expr) := do
        let m ← mkFreshExprMVar prop
        let (rest, _) ← withOptions (fun o => maxRecDepth.set (maxHeartbeats.set o 40000) 4000) <|
          withCurrHeartbeats <| runTactic m.mvarId! stx
        let pf ← instantiateMVars m
        pure (if rest.isEmpty && !pf.hasExprMVar && !pf.hasSorry then some pf else none)
    let proof? ← tryCatchRuntimeEx attempt fun _ => return none
    match proof? with
    | some pf => return some pf
    | none => saved.restore
  return none

/-- Prove `¬ ∀ vars, hyps → goal` at `values`, and have the kernel check it. -/
def confirm (vars : Array (FVarId × Expr)) (hyps : Array FVarId) (goal : Expr) (unfold : Array Name) (big : Bool) :
    MetaM (Except String Unit) := do
  let fvars ← sortFVarIds (vars.map (·.1) ++ hyps)
  let statement ← instantiateMVars (← mkForallFVars (fvars.map .fvar) goal)
  -- Let-variables of the context, by value.
  let statement ← zetaReduce statement
  if statement.hasFVar || statement.hasExprMVar then return .error "the statement depends on more than its numbers"
  -- From here on without the goal's context: a tactic would use its hypotheses, which are what is in question.
  withLCtx {} {} do
  let tactics := closers unfold big ++ (if big then closers unfold false |>.extract 0 2 else #[])
  let proof? : Except String Expr ← withLocalDeclD `h statement fun h => do
    let mut pf := h
    let mut type := statement
    for f in fvars do
      let .forallE _ d b _ := type | return Except.error "unexpected statement"
      let d ← Core.betaReduce d
      let arg ← match vars.find? (·.1 == f) with
        | some (_, v) => pure v
        | none =>
          match ← proveBy? d tactics with
          | some q => pure q
          | none => return Except.error s!"Lean did not check the hypothesis {← ppExpr d}"
      pf := mkApp pf arg
      type := b.instantiate1 arg
    type ← Core.betaReduce type
    match ← proveBy? (mkNot type) tactics with
    | some q => return Except.ok (← mkLambdaFVars #[h] (mkApp q pf))
    | none => return Except.error s!"Lean did not check that this fails: {← ppExpr type}"
  match proof? with
  | .error e => return .error e
  | .ok proof =>
    let proof ← instantiateMVars proof
    let type := mkNot statement
    let levels := (collectLevelParams (collectLevelParams {} type) proof).params.toList
    if proof.hasFVar || proof.hasExprMVar || proof.hasSorry then return .error "the proof is not complete"
    let decl := Declaration.thmDecl { name := `_leanboost_refuted, levelParams := levels, type, value := proof }
    let add : MetaM (Except String Unit) := withoutModifyingEnv do
      withOptions (fun o => o.setBool `Elab.async false) <| addDecl decl
      -- An `addDecl` that checks later only logs an error, so look at what the kernel has accepted.
      unless ((← getEnv).checked.get.find? `_leanboost_refuted).isSome do return .error "the kernel rejected the proof"
      let axioms := (← collectAxioms `_leanboost_refuted).filter
        (!#[``propext, ``Classical.choice, ``Quot.sound].contains ·)
      return if axioms.isEmpty then .ok () else .error s!"the proof uses the axioms {axioms}"
    tryCatchRuntimeEx add fun ex => return .error s!"the kernel rejected the proof: {← ex.toMessageData.toString}"

/-! ## Putting it together -/

structure Hyp where
  fvar     : FVarId
  name     : String
  type     : Expr
  form     : Fm
  unfolded : Bool

def ppRat (v : Rat) (ty : Ty) : String :=
  match ty with
  | .bool => if v == 1 then "true" else "false"
  | .prop => if v == 1 then "True" else "False"
  | _ => if v.den == 1 then toString v.num else s!"{v.num}/{v.den}"

/-- The natural numbers written in an expression. -/
partial def literalsOf (e : Expr) : Array Rat :=
  let rec go (e : Expr) (out : Array Rat) : Array Rat :=
    match e with
    | .lit (.natVal n) => if n ≤ 100000 && !out.contains (n : Int) then out.push (n : Int) else out
    | .app f a => go a (go f out)
    | .lam _ d b _ | .forallE _ d b _ => go b (go d out)
    | .letE _ t v b _ => go b (go v (go t out))
    | .mdata _ e | .proj _ _ e => go e out
    | _ => out
  go e #[]

/-- Constants of the project that a check may have to unfold. -/
def projectConstants (es : Array Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut out := #[]
  for e in es do
    for c in e.getUsedConstants do
      let root := (env.getModuleIdxFor? c).map (fun i => env.header.moduleNames[i.toNat]!.getRoot)
      let known := root.any fun r => #[`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets].contains r
      unless known || out.contains c do
        if let some (.defnInfo _) := env.find? c then
          unless c.isInternal || (← isInstance c) do out := out.push c
  return out

def run (goal : MVarId) (budgetMs : Nat) (runCode : Bool := true) : MetaM Json := do
  let t0 ← IO.monoMsNow
  -- With the names of the binders, for the answer.
  let count ← forallTelescope (← instantiateMVars (← goal.getType)) fun xs _ => return xs.size
  let (_, goal) ← goal.introNP count
  goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let mut st : ReadState := { runCode }
    let mut props : Array LocalDecl := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail || d.isLet then continue
      let type ← instantiateMVars d.type
      if ← isProp type then
        props := props.push d
      else if let some ty ← tyOf? type then
        st := { st with vars := st.vars.push { fvar := d.fvarId, name := d.userName.eraseMacroScopes.toString, ty } }
      else if let some sig ← sigOf? type then
        let name := d.userName.eraseMacroScopes.toString
        st := { st with vars := st.vars.push { fvar := d.fvarId, name, ty := sig.res, fn? := some sig } }
    let mut hyps : Array Hyp := #[]
    for d in props do
      let type ← instantiateMVars d.type
      let (form, st') ← (readFm type).run { st with unfolded := false, fuel := 400 }
      st := st'
      let name := d.userName.eraseMacroScopes.toString
      hyps := hyps.push { fvar := d.fvarId, name, type, form, unfolded := st'.unfolded }
    let (goalForm, st') ← (readFm target).run { st with fuel := 800 }
    st := st'
    let parts := hyps.foldl (init := #[]) fun out h => out ++ conjuncts h.form
    let vars := st.vars
    let used (i : Nat) : Bool := goalForm.mentions i || parts.any (·.mentions i)
    let free := (Array.range vars.size).filter fun i => !vars[i]!.bound && used i
    let defs : Defs := { codes := st.codes, fns := vars.map (·.fn?) }
    -- Those of the terms that were read, and then those that only the text has, as in `f 977`.
    let most : Rat := if st.codes.isEmpty then 1000000000000 else maxInput
    let literals := goalForm.numbers defs ++ parts.foldl (init := #[]) (fun out f => out ++ f.numbers defs) ++
      ((hyps.map (·.type)).push target).foldl (init := #[]) fun out e => out ++ literalsOf e
    let literals := literals.foldl (init := #[]) fun out c =>
      if out.contains c || c > most || c < -most || ratBits c > 64 then out else out.push c
    let p : Problem := {
      defs
      tys := vars.map (·.ty), size := vars.size, hyps := parts, goal := goalForm
      literals := literals.extract 0 12, hasCode := !st.codes.isEmpty }
    let show_ (e : Expr) : MetaM Json := return .str (toString (← ppExpr e))
    -- Hypotheses that arithmetic tactics do not see as such, and what they say.
    let mut hidden : Array Json := #[]
    for h in hyps do
      if h.unfolded && !(h.form matches .unknown) then
        let plain? ← match ← plainRelation? h.type with
          | some e => pure (some e)
          | none => do
            let mut e := h.type
            let mut found := none
            for _ in [0:6] do
              let some e' ← unfoldStep? e | break
              e := e'
              if #[``LE.le, ``LT.lt, ``Eq, ``And, ``Or, ``Not, ``Ne, ``Dvd.dvd].any e.isAppOf then
                found := some e
                break
            pure found
        if let some e := plain? then
          hidden := hidden.push (.mkObj [("name", .str h.name), ("type", ← show_ h.type), ("reads", ← show_ e)])
    let base := [("goal", ← show_ target), ("hidden", Json.arr hidden)]
    let unreadAt (env : Array Rat) : Array Hyp := hyps.filter fun h => (h.form.eval p.defs env).isNone
    if goalForm matches .unknown then
      return .mkObj ([("status", .str "unreadable"), ("search_ms", toJson ((← IO.monoMsNow) - t0))] ++ base)
    let found ← search p free true (t0 + budgetMs)
    let t1 ← IO.monoMsNow
    let base := base ++ [("tried", toJson found.tried), ("search_ms", toJson (t1 - t0))]
    let some env := found.env?
      | -- Nothing satisfies the hypotheses either: the statement may be empty.
        let sat ← search p free false (t1 + budgetMs / 3)
        -- Every combination up to this number, when the variables are natural numbers.
        let naturals := free.all fun i => vars[i]!.ty == .nat && vars[i]!.fn?.isNone
        let complete := match found.complete? with | some n => if naturals then toJson n else .null | none => .null
        let unread := hyps.filter fun h => h.form matches .unknown
        return .mkObj ([("status", .str (if sat.env?.isNone && !parts.isEmpty then "no_values" else "none_found")),
          ("complete_to", complete),
          ("unread", .arr (← unread.mapM fun h => do
            return .mkObj [("name", .str h.name), ("type", ← show_ h.type)]))] ++ base)
    let mut values : Array Json := #[]
    let mut assigned : Array (FVarId × Expr) := #[]
    let mut problem? : Option String := none
    let calls := goalForm.calls p.defs env ++ parts.foldl (init := #[]) fun out f => out ++ f.calls p.defs env
    let unread := unreadAt env
    let readHyps := hyps.filter fun h => !unread.any (·.fvar == h.fvar)
    let needed := (Lean.collectFVars (readHyps.foldl (init := {}) fun s h => Lean.collectFVars s h.type) target)
    for h : i in [0:vars.size] do
      let v := vars[i]
      if v.bound || !(free.contains i || needed.fvarSet.contains v.fvar) then continue
      if let some e := v.atom? then
        values := values.push (.mkObj [("name", ← show_ e), ("type", ← show_ (← inferType e)),
          ("value", .str (ppRat env[i]! v.ty)), ("atom", .bool true)])
        continue
      let type ← v.fvar.getType
      try
        let e ← match v.fn? with
          | none => valueExpr type v.ty env[i]!
          | some sig => fnExpr type sig env[i]! <| (calls.filter (·.1 == i)).foldl (init := #[]) fun out c =>
              if out.contains c.2 then out else out.push c.2
        assigned := assigned.push (v.fvar, e)
        let shown ← if v.fn?.isSome then show_ e else pure (.str (ppRat env[i]! v.ty))
        values := values.push (.mkObj [("name", .str v.name), ("type", ← show_ type),
          ("value", shown)])
      catch ex => problem? := some (← ex.toMessageData.toString)
    -- An unread hypothesis about other things does not limit these values.
    let mine := (vars.filter (!·.bound)).filterMap fun v => if v.atom?.isNone then some v.fvar else none
    let related ← unread.filterM fun h => do
      let deps ← (Lean.collectFVars {} h.type).addDependencies
      return mine.any deps.fvarSet.contains
    let unfold ← projectConstants ((readHyps.map (·.type)).push target)
    let atoms := free.any fun i => vars[i]!.atom?.isSome
    let big := goalForm.hasBig p.defs env || parts.any (·.hasBig p.defs env)
    let check (hyps : Array Hyp) : MetaM (Except String Unit) := do
      if let some e := problem? then return .error e
      if atoms then return .error "it depends on terms that were taken for any number"
      tryCatchRuntimeEx (confirm assigned (hyps.map (·.fvar)) target unfold big) fun ex =>
        return .error (← ex.toMessageData.toString)
    -- Lean may be able to prove the ones that could not be read, now that the values are known.
    let mut checked ← check (readHyps ++ related)
    let mut open_ := related
    if checked matches .ok _ then open_ := #[]
    else if !related.isEmpty then checked ← check readHyps
    let entry (h : Hyp) : MetaM Json := return .mkObj [("name", .str h.name), ("type", ← show_ h.type)]
    return .mkObj ([("status", .str (if open_.isEmpty && !atoms then "false" else "not_enough")),
      ("values", .arr values),
      ("confirmed", .bool (checked matches .ok _)),
      ("unread", .arr (← open_.mapM entry)),
      ("unrelated", .arr (← (unread.filter fun h => !related.any (·.fvar == h.fvar)).mapM entry)),
      ("check_ms", toJson ((← IO.monoMsNow) - t1))] ++
      (match checked with | .error e => [("unconfirmed", .str e)] | .ok _ => []) ++ base)

end LeanBoostSession.Refute
