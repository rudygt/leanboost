import Lean

/-! The `NormStmtExpr` key. The `.olean` scanner (`Scan.lean`) and the session worker (`Session.lean`)
both link this module, so a statement looked up gets the key of the theorems indexed with it. -/

open Lean

namespace NormScan

structure Hash128 where
  h1 : UInt64
  h2 : UInt64
  deriving BEq, Hashable, Inhabited

instance : ToString Hash128 where
  toString h :=
    let hex64 (x : UInt64) : String := Id.run do
      let digits := "0123456789abcdef".toList.toArray
      let mut s := ""
      for i in [0:16] do
        let shift := ((15 - i) * 4).toUInt64
        let nib := ((x >>> shift) &&& 0xf).toNat
        s := s.push digits[nib]!
      return s
    hex64 h.h1 ++ hex64 h.h2

@[inline] def mix64 (a b : UInt64) : UInt64 :=
  let z := a + b + 0x9e3779b97f4a7c15
  let z := (z ^^^ (z >>> 30)) * 0xbf58476d1ce4e5b9
  let z := (z ^^^ (z >>> 27)) * 0x94d049bb133111eb
  z ^^^ (z >>> 31)

@[inline] def mix128 (s : Hash128) (tag : UInt64) (val : UInt64) : Hash128 :=
  ⟨mix64 s.h1 (tag * 0x9e3779b97f4a7c15 ^^^ val),
   mix64 s.h2 (val * 0xbf58476d1ce4e5b9 ^^^ tag * 0x94d049bb133111eb)⟩

@[inline] def combine128 (s : Hash128) (tag : UInt64) (other : Hash128) : Hash128 :=
  mix128 (mix128 s tag other.h1) (tag + 1000) other.h2

def hashBytes128 (init : Hash128) (tag : UInt64) (bytes : ByteArray) : Hash128 := Id.run do
  let mut acc := mix128 init tag bytes.size.toUInt64
  let n := bytes.size
  let mut i := 0
  while i + 8 <= n do
    let w : UInt64 :=
      (bytes.get! i).toUInt64 |||
      ((bytes.get! (i + 1)).toUInt64 <<< 8) |||
      ((bytes.get! (i + 2)).toUInt64 <<< 16) |||
      ((bytes.get! (i + 3)).toUInt64 <<< 24) |||
      ((bytes.get! (i + 4)).toUInt64 <<< 32) |||
      ((bytes.get! (i + 5)).toUInt64 <<< 40) |||
      ((bytes.get! (i + 6)).toUInt64 <<< 48) |||
      ((bytes.get! (i + 7)).toUInt64 <<< 56)
    acc := mix128 acc (tag + 1) w
    i := i + 8
  if i < n then
    let mut tail : UInt64 := 0
    let mut shift : UInt64 := 0
    while i < n do
      tail := tail ||| ((bytes.get! i).toUInt64 <<< shift)
      shift := shift + 8
      i := i + 1
    acc := mix128 acc (tag + 2) tail
  return acc

def hashString128 (init : Hash128) (tag : UInt64) (s : String) : Hash128 :=
  hashBytes128 init tag s.toUTF8

partial def hashName128 (n : Name) (cache : Std.HashMap Name Hash128) : Hash128 × Std.HashMap Name Hash128 :=
  if let some h := cache[n]? then
    (h, cache)
  else
    let (h, cache') := match n with
      | .anonymous => ((⟨0x1111111111111111, 0x2222222222222222⟩ : Hash128), cache)
      | .str p s =>
        let (hp, c1) := hashName128 p cache
        (hashString128 hp 3 s, c1)
      | .num p k =>
        let (hp, c1) := hashName128 p cache
        (mix128 hp 4 k.toUInt64, c1)
    let c2 := if cache'.size > 200000 then {} else cache'
    (h, c2.insert n h)

partial def hashLevel128 (l : Level) (nc : Std.HashMap Name Hash128) : Hash128 × Std.HashMap Name Hash128 :=
  match l with
  | .zero => (⟨0x3333333333333333, 0x4444444444444444⟩, nc)
  | .succ l' =>
    let (hl, nc1) := hashLevel128 l' nc
    (mix128 hl 10 1, nc1)
  | .max l1 l2 =>
    let (h1, nc1) := hashLevel128 l1 nc
    let (h2, nc2) := hashLevel128 l2 nc1
    (combine128 h1 11 h2, nc2)
  | .imax l1 l2 =>
    let (h1, nc1) := hashLevel128 l1 nc
    let (h2, nc2) := hashLevel128 l2 nc1
    (combine128 h1 12 h2, nc2)
  | .param n =>
    let (hn, nc1) := hashName128 n nc
    (mix128 hn 13 1, nc1)
  | .mvar id =>
    let (hn, nc1) := hashName128 id.name nc
    (mix128 hn 14 1, nc1)

@[inline] def binderInfoTag : BinderInfo → UInt64
  | .default => 1
  | .implicit => 2
  | .strictImplicit => 3
  | .instImplicit => 4

def hashDataValue128 (dv : DataValue) (nc : Std.HashMap Name Hash128) : Hash128 × Std.HashMap Name Hash128 :=
  match dv with
  | .ofString s => (hashString128 ⟨0x51, 0x52⟩ 20 s, nc)
  | .ofBool b => (⟨0x53, if b then 1 else 0⟩, nc)
  | .ofName n =>
    let (hn, nc1) := hashName128 n nc
    (mix128 hn 21 1, nc1)
  | .ofNat k => (hashString128 ⟨0x54, 0x55⟩ 22 (toString k), nc)
  | .ofInt i => (hashString128 ⟨0x56, 0x57⟩ 23 (toString i), nc)
  | .ofSyntax _ => (⟨0x58, 0x59⟩, nc)

def hashMData128 (md : MData) (nc : Std.HashMap Name Hash128) : Hash128 × Std.HashMap Name Hash128 := Id.run do
  let mut acc : Hash128 := ⟨0x60, 0x61⟩
  let mut ncCur := nc
  for (k, v) in md.entries do
    let (hk, nc1) := hashName128 k ncCur
    let (hv, nc2) := hashDataValue128 v nc1
    acc := combine128 (combine128 acc 24 hk) 25 hv
    ncCur := nc2
  return (acc, ncCur)

structure HashState where
  nameCache : Std.HashMap Name Hash128 := {}
  exprCache : ExprStructMap Hash128 := {}

partial def hashExpr128 (e : Expr) : StateM HashState Hash128 := do
  let st ← get
  if let some h := st.exprCache[ExprStructEq.mk e]? then
    return h
  let h ← match e with
    | .bvar idx => pure <| mix128 ⟨0x100, 0x101⟩ 30 idx.toUInt64
    | .fvar id =>
      let (hn, nc1) := hashName128 id.name (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      pure <| mix128 hn 31 1
    | .mvar id =>
      let (hn, nc1) := hashName128 id.name (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      pure <| mix128 hn 32 1
    | .sort l =>
      let (hl, nc1) := hashLevel128 l (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      pure <| mix128 hl 33 1
    | .const n ls =>
      let (hn, nc1) := hashName128 n (← get).nameCache
      let mut ncCur := nc1
      let mut acc := mix128 hn 34 ls.length.toUInt64
      for l in ls do
        let (hl, ncNext) := hashLevel128 l ncCur
        ncCur := ncNext
        acc := combine128 acc 35 hl
      modify fun s => { s with nameCache := ncCur }
      pure acc
    | .app f a =>
      let hf ← hashExpr128 f
      let ha ← hashExpr128 a
      pure <| combine128 (mix128 hf 36 1) 37 ha
    | .lam n t b bi =>
      let (hn, nc1) := hashName128 n (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      let ht ← hashExpr128 t
      let hb ← hashExpr128 b
      pure <| mix128 (combine128 (combine128 (mix128 hn 38 1) 39 ht) 40 hb) 41 (binderInfoTag bi)
    | .forallE n t b bi =>
      let (hn, nc1) := hashName128 n (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      let ht ← hashExpr128 t
      let hb ← hashExpr128 b
      pure <| mix128 (combine128 (combine128 (mix128 hn 42 1) 43 ht) 44 hb) 45 (binderInfoTag bi)
    | .letE n t v b nd =>
      let (hn, nc1) := hashName128 n (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      let ht ← hashExpr128 t
      let hv ← hashExpr128 v
      let hb ← hashExpr128 b
      pure <| mix128 (combine128 (combine128 (combine128 (mix128 hn 46 1) 47 ht) 48 hv) 49 hb) 50 (if nd then 1 else 0)
    | .lit l =>
      -- Not a `match`: Lean 4.38 added byte array literals, which no pattern can name on older versions.
      if let .natVal k := l then pure <| hashString128 ⟨0x110, 0x111⟩ 51 (toString k)
      else if let .strVal s := l then pure <| hashString128 ⟨0x112, 0x113⟩ 52 s
      else pure <| hashString128 ⟨0x114, 0x115⟩ 56 (reprStr l)
    | .mdata md b =>
      let (hmd, nc1) := hashMData128 md (← get).nameCache
      modify fun s => { s with nameCache := nc1 }
      let hb ← hashExpr128 b
      pure <| combine128 hmd 53 hb
    | .proj s i b =>
      let (hs, nc1) := hashName128 s (← get).nameCache
      modify fun st => { st with nameCache := nc1 }
      let hb ← hashExpr128 b
      pure <| mix128 (combine128 hs 54 hb) 55 i.toUInt64
  modify fun st =>
    let ec := if st.exprCache.size > 200000 then {} else st.exprCache
    { st with exprCache := ec.insert (ExprStructEq.mk e) h }
  return h

def hashDeclType (lvls : List Name) (e : Expr) : StateM HashState Hash128 := do
  let mut acc : Hash128 := ⟨0x700, 0x701⟩
  let mut nc := (← get).nameCache
  acc := mix128 acc 60 lvls.length.toUInt64
  for p in lvls do
    let (hp, nc1) := hashName128 p nc
    nc := nc1
    acc := combine128 acc 61 hp
  modify fun s => { s with nameCache := nc }
  let he ← hashExpr128 e
  return combine128 acc 62 he

@[inline] def normBinderInfo : BinderInfo → BinderInfo
  | .instImplicit => .instImplicit
  | _ => .default

def canonLevel (lvlMap : Std.HashMap Name Level) (l : Level) : Level :=
  match l with
  | .zero => .zero
  | .succ l' => .succ (canonLevel lvlMap l')
  | .max l1 l2 => mkLevelMax' (canonLevel lvlMap l1) (canonLevel lvlMap l2)
  | .imax l1 l2 => mkLevelIMax' (canonLevel lvlMap l1) (canonLevel lvlMap l2)
  | .param n => lvlMap[n]?.getD l
  | .mvar _ => l

@[inline] def rewriteNormApp (e : Expr) : Expr :=
  match e with
  | .app (.app (.app (.app (.const ``GT.gt lvls) α) inst) a) b =>
    mkApp4 (.const ``LT.lt lvls) α inst b a
  | .app (.app (.app (.app (.const ``GE.ge lvls) α) inst) a) b =>
    mkApp4 (.const ``LE.le lvls) α inst b a
  | .app (.app (.app (.const ``Ne lvls) α) a) b =>
    .app (.const ``Not []) (mkApp3 (.const ``Eq lvls) α a b)
  | _ => e

structure NormFlags where
  hasGT : Bool := false
  hasGE : Bool := false
  hasNe : Bool := false
  hasMData : Bool := false
  hasImpBinder : Bool := false
  deriving Inhabited

def NormFlags.toTag (f : NormFlags) : String :=
  let parts : List String :=
    (if f.hasGT then ["gt"] else []) ++
    (if f.hasGE then ["ge"] else []) ++
    (if f.hasNe then ["ne"] else []) ++
    (if f.hasMData then ["mdata"] else []) ++
    (if f.hasImpBinder then ["imp"] else [])
  if parts.isEmpty then "-" else ",".intercalate parts

/-- Memoized alpha-normalization: erase binderNames and strip mdata, preserving BinderInfo, levelParams, and GT/GE/Ne. -/
partial def alphaExprGo (e : Expr) : StateM (ExprStructMap Expr) Expr := do
  if let some res := (← get)[ExprStructEq.mk e]? then
    return res
  let res ← match e with
    | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ | .lit _ => pure e
    | .mdata _ b => alphaExprGo b
    | .proj s i b => pure <| .proj s i (← alphaExprGo b)
    | .app f a => pure <| .app (← alphaExprGo f) (← alphaExprGo a)
    | .lam _ t b bi => pure <| .lam .anonymous (← alphaExprGo t) (← alphaExprGo b) bi
    | .forallE _ t b bi => pure <| .forallE .anonymous (← alphaExprGo t) (← alphaExprGo b) bi
    | .letE _ t v b nd => pure <| .letE .anonymous (← alphaExprGo t) (← alphaExprGo v) (← alphaExprGo b) nd
  modify fun m => m.insert (ExprStructEq.mk e) res
  return res

/-- Memoized full `NormStmtExpr` canonicalization in a single DAG pass. -/
partial def normExprGo (lvlMap : Std.HashMap Name Level) (e : Expr) :
    StateM (ExprStructMap Expr × NormFlags) Expr := do
  if let some res := (← get).1[ExprStructEq.mk e]? then
    return res
  let res ← match e with
    | .bvar _ | .fvar _ | .mvar _ | .lit _ => pure e
    | .sort l => pure <| .sort (canonLevel lvlMap l)
    | .const n ls => pure <| .const n (ls.map (canonLevel lvlMap))
    | .mdata _ b =>
      modify fun (m, fl) => (m, { fl with hasMData := true })
      normExprGo lvlMap b
    | .proj s i b => pure <| .proj s i (← normExprGo lvlMap b)
    | .lam _ t b bi =>
      if bi == .implicit || bi == .strictImplicit then
        modify fun (m, fl) => (m, { fl with hasImpBinder := true })
      pure <| .lam .anonymous (← normExprGo lvlMap t) (← normExprGo lvlMap b) (normBinderInfo bi)
    | .forallE _ t b bi =>
      if bi == .implicit || bi == .strictImplicit then
        modify fun (m, fl) => (m, { fl with hasImpBinder := true })
      pure <| .forallE .anonymous (← normExprGo lvlMap t) (← normExprGo lvlMap b) (normBinderInfo bi)
    | .letE _ t v b nd =>
      pure <| .letE .anonymous (← normExprGo lvlMap t) (← normExprGo lvlMap v) (← normExprGo lvlMap b) nd
    | .app f a =>
      let f' ← normExprGo lvlMap f
      let a' ← normExprGo lvlMap a
      let combined := Expr.app f' a'
      match combined with
      | .app (.app (.app (.app (.const ``GT.gt _) _) _) _) _ =>
        modify fun (m, fl) => (m, { fl with hasGT := true })
      | .app (.app (.app (.app (.const ``GE.ge _) _) _) _) _ =>
        modify fun (m, fl) => (m, { fl with hasGE := true })
      | .app (.app (.app (.const ``Ne _) _) _) _ =>
        modify fun (m, fl) => (m, { fl with hasNe := true })
      | _ => pure ()
      pure <| rewriteNormApp combined
  modify fun (m, fl) => (m.insert (ExprStructEq.mk e) res, fl)
  return res

def mkLevelMap (lvls : List Name) : Std.HashMap Name Level × List Name := Id.run do
  let mut m : Std.HashMap Name Level := {}
  let mut canon : List Name := []
  let mut i := 0
  for p in lvls do
    let cn := Name.mkSimple s!"_u{i}"
    m := m.insert p (Level.param cn)
    canon := canon ++ [cn]
    i := i + 1
  return (m, canon)

/-- The session's key for a statement it looks up: the `normH` that `Scan.lean` writes for a theorem. -/
def computeNormKey (levelParams : List Name) (type : Expr) : String :=
  let (lvlMap, canonLvls) := mkLevelMap levelParams
  let (normE, _) := (normExprGo lvlMap type).run ({}, {})
  let (normH, _) := (hashDeclType canonLvls normE).run {}
  toString normH

partial def orders : List Name → List (List Name)
  | [] => [[]]
  | ns => ns.flatMap fun n => (orders (ns.erase n)).map (n :: ·)

def computeNormKeysAnyLevelOrder (levelParams : List Name) (type : Expr) : Array String :=
  let candidates := if levelParams.length ≤ 6 then orders levelParams else [levelParams]
  candidates.foldl (init := #[]) fun keys ls =>
    let k := computeNormKey ls type
    if keys.contains k then keys else keys.push k

def classifyDecl (name : Name) : String :=
  let userName := privateToUserName name
  let isEqDef := match userName with
    | .str _ "eq_def" => true
    | _ => false
  if userName.isInternalDetail || isEqDef then
    "aux"
  else if isPrivateName name then
    "priv"
  else
    "user"

end NormScan

