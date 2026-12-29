import Lean
import NormScan
open Lean
namespace Alg
/-- 2^127 - 1 -/
def P : Nat := 170141183460469231731687303715884105727
@[inline] def add (a b : Nat) := (a + b) % P
@[inline] def sub (a b : Nat) := (a + (P - b)) % P
@[inline] def mul (a b : Nat) := (a * b) % P
partial def pw (a n : Nat) : Nat := if n == 0 then 1 else
  let h := pw (mul a a) (n / 2); if n % 2 == 1 then mul a h else h
/-- A pseudorandom field element from a tag and values. -/
def H (tag : UInt64) (xs : Array Nat) : Nat := Id.run do
  let mut s : NormScan.Hash128 := ⟨0x9e37 + tag, 0x79b9 ^^^ tag⟩
  for x in xs do
    s := NormScan.mix128 s 1 (UInt64.ofNat (x % 18446744073709551616))
    s := NormScan.mix128 s 2 (UInt64.ofNat (x / 18446744073709551616))
  return (s.h1.toNat * 18446744073709551616 + s.h2.toNat) % P
def hName (n : Name) : Nat := let (h, _) := NormScan.hashName128 n {}; (h.h1.toNat * 18446744073709551616 + h.h2.toNat) % P

def isInt (t : Expr) : Bool := t.isConstOf ``Nat || t.isConstOf ``Int
def isNum (t : Expr) : Bool := isInt t || t.isConstOf ``Rat
def lit? (e : Expr) : Option Nat := match e with
  | .lit (.natVal n) => some n
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal n))) _ => some n
  | _ => none

/-- `env` holds the value of each bound variable, innermost last. -/
partial def ev (env : Array Nat) (e₀ : Expr) : Nat :=
  let e := NormScan.rewriteNormApp e₀.consumeMData
  let opaq (_ : Unit) : Nat := match e with
    | .app f a => H 1 #[ev env f, ev env a]
    | .lam _ t b _ => H 2 #[ev env t, ev (env.push (H 90 #[env.size])) b]
    | .forallE _ t b _ => if b.hasLooseBVar 0 then H 3 #[ev env t, ev (env.push (H 90 #[env.size])) b]
                          else H 4 #[ev env t, ev (env.push 0) b]
    | .letE _ t v b _ => H 5 #[ev env t, ev env v, ev (env.push (H 90 #[env.size])) b]
    | .proj s i b => H 6 #[hName s, i, ev env b]
    | .const n _ => hName n
    | .lit (.natVal n) => n % P
    | .sort l => H 7 #[if l.isZero then 0 else 1]
    | .bvar i => env[env.size - 1 - i]?.getD 7
    | .mdata _ b => ev env b
    | _ => H 8 #[e.hash.toNat]
  let sym (tag : UInt64) (a b : Nat) := H tag #[add (H 60 #[a]) (H 60 #[b])]
  let le (neg strict : Bool) (t a b : Expr) : Nat :=
    -- `a ≤ b` is `0 ≤ b - a`; on whole numbers `a < b` is `a + 1 ≤ b`; `¬ a ≤ b` is `b < a`
    let (a, b, strict) := if neg then (b, a, !strict) else (a, b, strict)
    let d := sub (ev env b) (ev env a)
    if isInt t then H 20 #[if strict then sub d 1 else d] else H (if strict then 21 else 20) #[d]
  let eq (t a b : Expr) : Nat :=
    if isNum t then let d := sub (ev env a) (ev env b); H 22 #[min d (sub 0 d)]
    else sym 23 (ev env a) (ev env b)
  match e with
  | .app .. =>
    let args := e.getAppArgs
    match e.getAppFn, args.size with
    | .const ``HAdd.hAdd _, 6 => if isNum args[0]! then add (ev env args[4]!) (ev env args[5]!) else opaq ()
    | .const ``HMul.hMul _, 6 => if isNum args[0]! then mul (ev env args[4]!) (ev env args[5]!) else opaq ()
    | .const ``HSub.hSub _, 6 =>
      if isNum args[0]! && !args[0]!.isConstOf ``Nat then sub (ev env args[4]!) (ev env args[5]!) else opaq ()
    | .const ``Neg.neg _, 3 => if isNum args[0]! then sub 0 (ev env args[2]!) else opaq ()
    | .const ``HPow.hPow _, 6 => match lit? args[5]! with
      | some n => if isNum args[0]! then pw (ev env args[4]!) n else opaq ()
      | none => opaq ()
    | .const ``OfNat.ofNat _, 3 => match lit? e with
      | some n => if isNum args[0]! then n % P else opaq ()
      | none => opaq ()
    | .const ``Nat.succ _, 1 => add (ev env args[0]!) 1
    | .const ``LT.lt _, 4 => if isNum args[0]! then le false true args[0]! args[2]! args[3]! else opaq ()
    | .const ``LE.le _, 4 => if isNum args[0]! then le false false args[0]! args[2]! args[3]! else opaq ()
    | .const ``Eq _, 3 => eq args[0]! args[1]! args[2]!
    | .const ``Ne _, 3 => H 30 #[eq args[0]! args[1]! args[2]!]
    | .const ``Iff _, 2 => sym 24 (ev env args[0]!) (ev env args[1]!)
    | .const ``And _, 2 => sym 25 (ev env args[0]!) (ev env args[1]!)
    | .const ``Or _, 2 => sym 26 (ev env args[0]!) (ev env args[1]!)
    | .const ``Not _, 1 =>
      let a := NormScan.rewriteNormApp args[0]!.consumeMData
      let as := a.getAppArgs
      match a.getAppFn, as.size with
      | .const ``LE.le _, 4 => if isNum as[0]! then le true false as[0]! as[2]! as[3]! else opaq2 env a
      | .const ``LT.lt _, 4 => if isNum as[0]! then le true true as[0]! as[2]! as[3]! else opaq2 env a
      | _, _ => opaq2 env a
    | _, _ => opaq ()
  | .const ``Nat.zero _ => 0
  | _ => opaq ()
where opaq2 (env : Array Nat) (a : Expr) : Nat := H 30 #[ev env a]

/-- A statement's key, whatever the order and names of its variables and hypotheses. -/
def key (ty : Expr) : Nat := Id.run do
  let mut bs : Array Expr := #[]
  let mut used : Array Bool := #[]
  let mut t := ty.consumeMData
  while true do
    match t with
    | .forallE _ d b _ => bs := bs.push d; used := used.push (b.hasLooseBVar 0); t := b.consumeMData
    | _ => break
  let n := bs.size
  let stmt (vs : Array Nat) : Nat := Id.run do
    let mut s := 0
    for i in [0:n] do
      s := add s (H 50 #[ev (vs.extract 0 i) bs[i]!, if used[i]! then vs[i]! else 0])
    return H 51 #[s, ev vs t]
  -- Tell the variables apart by the role they play: mark one at a time, and compare.
  let mut col : Array Nat := (Array.range n).map fun i => if used[i]! then H 40 #[1] else 0
  if n ≤ 12 then
    for round in [0:n + 2] do
      let mut next := col
      for i in [0:n] do
        if used[i]! then next := next.set! i (H 41 #[col[i]!, stmt (col.set! i (H 42 #[col[i]!, 5]))])
      col := next
      if round ≥ 1 then
        -- Two variables with the same role: single one out, and look again.
        let mut tie : Option Nat := none
        for i in [0:n] do
          if used[i]! && tie.isNone && (Array.range n).any (fun j => j != i && used[j]! && col[j]! == col[i]!) then tie := some i
        match tie with
        | some i => col := col.set! i (H 43 #[col[i]!])
        | none => break
  else col := (Array.range n).map fun i => if used[i]! then H 44 #[i] else 0
  return stmt col

/-- The conclusion says `x = x` or `P ↔ P` once the arithmetic is done. -/
partial def trivialConcl (env : Array Nat) (e : Expr) : Bool :=
  match e.consumeMData with
  | .forallE _ _ b _ => trivialConcl (env.push (H 44 #[env.size])) b
  | .app (.app (.app (.const ``Eq _) _) a) b => ev env a == ev env b
  | .app (.app (.const ``Iff _) a) b => ev env a == ev env b
  | _ => false

/-- Whether some equation or inequality on numbers is in the statement. -/
def numeric (ty : Expr) : Bool := (ty.find? fun e => match e with
  | .app (.app (.app (.app (.const n _) t) _) _) _ => (n == ``LE.le || n == ``LT.lt || n == ``GE.ge || n == ``GT.gt) && isNum t
  | .app (.app (.app (.const n _) t) _) _ => (n == ``Eq || n == ``Ne) && isNum t
  | _ => false).isSome
end Alg

open Alg in
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) [⟨"."⟩]
  let mods := args.map fun a => ({ module := a.toName } : Import)
  let env ← importModules mods.toArray {} (trustLevel := 1024)
  let mut rows : Array (Name × Expr × List Name) := #[]
  for (n, ci) in env.constants.map₁.toList do
    if let .thmInfo tv := ci then
      if NormScan.classifyDecl n == "user" && numeric tv.type then rows := rows.push (n, tv.type, tv.levelParams)
  if mods.any (·.module == `Demo) then
    let ty (n : String) := (env.find? n.toName).get!
    for (tag, k) in [("same", 14), ("diff", 12)] do
      for i in [1:k+1] do
        if (env.find? s!"{tag}{i}a".toName).isSome then
          let a := ty s!"{tag}{i}a"; let b := ty s!"{tag}{i}b"
          let o := NormScan.computeNormKey a.levelParams a.type == NormScan.computeNormKey b.levelParams b.type
          IO.println s!"{tag}{i}: today {if o then "match" else "-"}, new {if key a.type == key b.type then "match" else "-"}"
    return
  let t0 ← IO.monoMsNow
  let old := rows.map fun (_, t, l) => NormScan.computeNormKey l t
  let c := old.foldl (fun a s => a + s.length) 0
  let t1 ← IO.monoMsNow
  let new := rows.map fun (_, t, _) => key t
  let c2 := new.foldl (fun a s => a ^^^ s) 0
  let t2 ← IO.monoMsNow
  IO.println s!"numeric theorems {rows.size}; today's key {t1 - t0} ms, new key {t2 - t1} ms ({c % 2}{c2 % 2})"
  let mut g : Std.HashMap Nat (Array (Name × String)) := {}
  let mut og : Std.HashMap String Nat := {}
  for i in [0:rows.size] do
    g := g.alter new[i]! fun a => some ((a.getD #[]).push (rows[i]!.1, old[i]!))
    og := og.alter old[i]! fun a => some (a.getD 0 + 1)
  let oldDup := og.fold (fun a _ v => if v > 1 then a + v else a) 0
  let newDup := g.fold (fun a _ v => if v.size > 1 then a + v.size else a) 0
  IO.println s!"theorems with a twin: today {oldDup}, new {newDup}"
  let mut triv := 0
  let mut oldNT : Std.HashMap String Nat := {}
  let mut newNT : Std.HashMap Nat Nat := {}
  for i in [0:rows.size] do
    if trivialConcl #[] rows[i]!.2.1 then triv := triv + 1
    else
      oldNT := oldNT.alter old[i]! fun a => some (a.getD 0 + 1)
      newNT := newNT.alter new[i]! fun a => some (a.getD 0 + 1)
  let f {α} [BEq α] [Hashable α] (m : Std.HashMap α Nat) := m.fold (fun a _ v => if v > 1 then a + v else a) 0
  IO.println s!"arithmetic alone proves: {triv}; twins among the other {rows.size - triv}: today {f oldNT}, new {f newNT}"
  -- twins today's key finds that the new one would lose
  let mut lost := 0
  let mut first : Std.HashMap String Nat := {}
  for i in [0:rows.size] do
    match first[old[i]!]? with
    | some k => if k != new[i]! then lost := lost + 1; IO.println s!"lost {rows[i]!.1}"
    | none => first := first.insert old[i]! new[i]!
  IO.println s!"twins lost: {lost}"
  let mut out := #[]
  for (_, v) in g.toList do
    let ks := v.foldl (fun (a : Array String) x => if a.contains x.2 then a else a.push x.2) #[]
    if ks.size > 1 then out := out.push (v.map (·.1.toString))
  IO.println s!"new groups that join different keys: {out.size}"
  if (← IO.getEnv "SHOW").isSome then
    let mut k := 0
    for v in out.qsort (fun a b => hash a[0]! < hash b[0]!) do
      k := k + 1
      if k > 22 then break
      IO.println "S"
      for n in v.toList.take 4 do
        let some ci := env.find? n.toName | continue
        let (f, _) ← (Meta.MetaM.run' (Meta.ppExpr ci.type)).toIO { fileName := "", fileMap := default } { env }
        IO.println s!"S   {n} : {(toString f).replace "\n" " "}"
  for v in out.qsort (fun a b => a[0]! < b[0]!) do IO.println ("G " ++ " | ".intercalate v.toList)
