import Lean
import Lean.Elab.Frontend
import REPL.JSON
import REPL.Frontend
import REPL.Lean.ContextInfo
import REPL.Lean.Environment
import REPL.Lean.InfoTree
import REPL.Snapshots

open Lean Elab

@[extern "leanboost_fork"] opaque leanboostFork : IO UInt32
@[extern "leanboost_waitpid"] opaque leanboostWaitpid (pid : UInt32) : IO UInt32
@[extern "leanboost_exit"] opaque leanboostExitNow (code : UInt32) : IO Unit
@[extern "leanboost_reset_task_manager"] opaque leanboostResetTaskManager : IO Unit
@[extern "leanboost_seal_heap"] opaque leanboostSealHeap : IO Bool
@[extern "leanboost_mark_deep"] opaque leanboostMarkDeep (env : @& Environment) : IO UInt64
@[extern "leanboost_mark_deep"] opaque leanboostMarkDeepAll (envs : @& Array Environment) : IO UInt64
@[extern "leanboost_stdin_ready"] opaque leanboostStdinReady : IO Bool

namespace LeanBoostSession

/--
`Elab.processHeaderCore` (the same from Lean 4.33 to 4.37), except that the imports' initializers
see `initOpts`. The import level is the command line's, whatever `initOpts` says.

A worker that loads native code passes `Elab.inServer` there for a `module` file, as the language
server does. Into a module, Lean otherwise runs only the `meta_initialize_*` half of a non-`meta`
import, but the compiler can put constants that native `meta` code reads, such as the boxed
literals it hoists out of a `meta` def, in the runtime half: that code then reads NULL and crashes,
during the import itself when a `meta` constant is computed from them. With `Elab.inServer`, each
import's `runtime_initialize_*` runs before its `meta_initialize_*`.
-/
def processHeader (startPos : String.Pos.Raw) (imports : Array Import) (isModule : Bool)
    (opts initOpts : Options) (messages : MessageLog) (inputCtx : Parser.InputContext)
    (mainModule : Name) (package? : Option PkgId) (arts : NameMap ImportArtifacts)
    (headerStx : HeaderSyntax) : IO (Environment × MessageLog) := do
  let level := if isModule then .exported else .private
  let (env, messages) ← try
    let env ← importModules (leakEnv := true) (loadExts := true) (level := level) imports initOpts 0 #[] arts
    pure (env, messages)
  catch e =>
    let env ← mkEmptyEnvironment
    let pos := inputCtx.fileMap.toPosition startPos
    pure (env, messages.add { fileName := inputCtx.fileName, data := toString e, pos := pos })
  let env := env.setMainModule mainModule |>.setModulePackage package?
  let messages := checkDeprecatedImports env imports opts inputCtx startPos messages (some headerStx) none
  let messages := checkModuleNamePortability mainModule inputCtx startPos messages
  return (env, messages)

/-! ## Exact 128-bit `NormStmtExpr` key (the lemma store's `.olean` scanner computes the same key) -/
namespace NormStmt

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
    | .lit (.natVal k) =>
      pure <| hashString128 ⟨0x110, 0x111⟩ 51 (toString k)
    | .lit (.strVal s) =>
      pure <| hashString128 ⟨0x112, 0x113⟩ 52 s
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

partial def normExprGo (lvlMap : Std.HashMap Name Level) (e : Expr) :
    StateM (ExprStructMap Expr) Expr := do
  if let some res := (← get)[ExprStructEq.mk e]? then
    return res
  let res ← match e with
    | .bvar _ | .fvar _ | .mvar _ | .lit _ => pure e
    | .sort l => pure <| .sort (canonLevel lvlMap l)
    | .const n ls => pure <| .const n (ls.map (canonLevel lvlMap))
    | .mdata _ b => normExprGo lvlMap b
    | .proj s i b => pure <| .proj s i (← normExprGo lvlMap b)
    | .lam _ t b bi =>
      pure <| .lam .anonymous (← normExprGo lvlMap t) (← normExprGo lvlMap b) (normBinderInfo bi)
    | .forallE _ t b bi =>
      pure <| .forallE .anonymous (← normExprGo lvlMap t) (← normExprGo lvlMap b) (normBinderInfo bi)
    | .letE _ t v b nd =>
      pure <| .letE .anonymous (← normExprGo lvlMap t) (← normExprGo lvlMap v) (← normExprGo lvlMap b) nd
    | .app f a =>
      let f' ← normExprGo lvlMap f
      let a' ← normExprGo lvlMap a
      pure <| rewriteNormApp (Expr.app f' a')
  modify fun m => m.insert (ExprStructEq.mk e) res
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

def computeNormKey (levelParams : List Name) (type : Expr) : String :=
  let (lvlMap, canonLvls) := mkLevelMap levelParams
  let (normE, _) := (normExprGo lvlMap type).run {}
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

end NormStmt

/-! ## Diagnostic & Checkpoint Types -/

structure DiagEntry where
  severity : String
  line     : Nat
  col      : Nat
  endLine  : Nat
  endCol   : Nat
  message  : String
  deriving Inhabited

def DiagEntry.encodeJson (d : DiagEntry) : Json :=
  Json.mkObj [
    ("severity", Json.str d.severity),
    ("line", toJson d.line),
    ("col", toJson d.col),
    ("end_line", toJson d.endLine),
    ("end_col", toJson d.endCol),
    ("message", Json.str d.message)
  ]

def messageToDiag (m : Message) : IO DiagEntry := do
  let sev := match m.severity with
    | .error => "error"
    | .warning => "warning"
    | .information => "information"
  let endPos := m.endPos.getD m.pos
  let txt := (← m.data.toString).trimAscii.toString
  return {
    severity := sev
    line := m.pos.line
    col := m.pos.column
    endLine := endPos.line
    endCol := endPos.column
    message := txt
  }

structure CmdCheckpoint where
  /-- Unique per elaborated state; a spliced (shifted) checkpoint keeps the id of the state it carries. -/
  id          : Nat
  startByte   : Nat
  endByte     : Nat
  endLine     : Nat
  cmdSlice    : String
  parserAfter : Parser.ModuleParserState
  stateAfter  : Command.State
  diags       : Array DiagEntry
  isTerminal  : Bool
  /-- For a `theorem`/`lemma`/`example`: the command text before its body. -/
  proofHeader? : Option String
  /-- The command cannot observe the proof of an earlier theorem (`blindToProofs`). -/
  blindToProofs : Bool
  /-- `stateAfter.env` may hold an outdated proof of an earlier theorem: the checkpoint was spliced after
  a proof edit, or elaborated on such a state. Only commands with `blindToProofs` may run on it. -/
  staleProofs : Bool

/-- The text a file had when its checkpoints were taken, and the checkpoints. -/
structure FileCache where
  text : String
  cps  : Array CmdCheckpoint

structure HeaderSpec where
  isModule : Bool
  imports  : Array Import
  deriving BEq

def makeHeaderSpec (hdr : HeaderSyntax) : HeaderSpec :=
  { isModule := hdr.isModule, imports := hdr.imports }

def sliceBytes (s : String) (b0 b1 : Nat) : String :=
  if b0 <= b1 && b1 <= s.utf8ByteSize then
    String.fromUTF8! (s.toUTF8.extract b0 b1)
  else
    ""

def setScopeOpts (st : Command.State) (f : Options → Options) : Command.State :=
  match st.scopes with
  | sc :: rest => { st with scopes := { sc with opts := f sc.opts } :: rest }
  | [] => st

def cleanStateForCache (st : Command.State) : Command.State :=
  { st with
    messages := {}
    infoState := { enabled := false }
    traceState := {} }

/-- Project options as `lean -D name=value` passes them: unparsed strings, `weak.` prefixes kept.
`Language.Lean.reparseOptions` resolves them once the imports have declared their options. -/
def rawOptionsFromJson (j : Json) : Options := Id.run do
  let mut o : Options := {}
  if let .ok obj := j.getObj? then
    for (k, v) in obj.toArray do
      let val := match v with
        | .str s => s
        | other => other.compress
      o := o.insert k.toName (.ofString val)
  return o

/-- Commands are elaborated by driving `elabCommandTopLevel` directly, which reports messages only
in the command state when `Elab.async` is off; async elaboration would drop proof and linter
messages that land in snapshot tasks. -/
def syncOpts (o : Options) : Options := o.setBool `Elab.async false

def probeOpts (base : Options) : Options :=
  syncOpts base |>.setBool `warningAsError false

/-! ## Single-Command Step Helper -/

/-- Parse the next command without elaborating it. -/
def peekNextCommand (ictx : Parser.InputContext) (pstate : Parser.ModuleParserState) (cmdState : Command.State) :
    Syntax × Parser.ModuleParserState × MessageLog :=
  let scope := cmdState.scopes.head!
  let pmctx : Parser.ParserModuleContext := {
    env := cmdState.env
    options := scope.opts
    currNamespace := scope.currNamespace
    openDecls := scope.openDecls
  }
  Parser.parseCommand ictx pmctx pstate {}

structure StepResult where
  isTerm      : Bool
  stx         : Syntax
  parserAfter : Parser.ModuleParserState
  stateAfter  : Command.State
  diags       : Array DiagEntry
  trees       : List InfoTree

/-- Elaborate exactly one command starting from `(pstate, cmdState)`. Linters such as
`unusedVariables` read the command's info trees, so a check that should match `lean` enables them;
the trees are dropped with the command state's `infoState` afterwards.

The command is parsed here, not by `Frontend.processCommand`: `elabCommandTopLevel` starts by emptying
the message log, which would drop the parse errors that `lean` reports. -/
def stepOneCommand
    (ictx : Parser.InputContext)
    (pstate : Parser.ModuleParserState)
    (cmdState : Command.State)
    (enableInfo : Bool := false) : IO StepResult := do
  let (stx, parserAfter, parseMsgs) := peekNextCommand ictx pstate cmdState
  let initState := { cmdState with
    messages := {}
    infoState := { enabled := enableInfo }
    traceState := {} }
  let fctx : Frontend.Context := { inputCtx := ictx }
  let fst : Frontend.State := {
    commandState := initState
    parserState := parserAfter
    cmdPos := pstate.pos
    commands := #[stx]
  }
  let (_, fst') ← ((Frontend.elabCommandAtFrontend stx).run fctx).run fst
  let stAfter := fst'.commandState
  let mut diags : Array DiagEntry := #[]
  for m in (parseMsgs ++ stAfter.messages).toList do
    diags := diags.push (← messageToDiag m)
  return {
    isTerm := Parser.isTerminalCommand stx, stx, parserAfter
    stateAfter := stAfter, diags, trees := stAfter.infoState.trees.toList }

/-! ## Checkpoints: prefix reuse, proof-only edits, advancement -/

/-- The body (`declVal`) of a `theorem`, `lemma` or `example`, also under `… in`. -/
partial def proofBody? (stx : Syntax) : Option Syntax :=
  if stx.getKind == ``Lean.Parser.Command.in then
    proofBody? stx[2]
  else
    let decl := stx[1]
    let kw := decl[0]
    if kw.isAtom && ["theorem", "lemma", "example"].contains kw.getAtomVal then decl.getArgs.back? else none

/-- Commands whose elaboration cannot observe the proof of an earlier theorem: declarations, the
file's structure, and syntax extensions. -/
def proofBlindKinds : Array SyntaxNodeKind := #[
  ``Lean.Parser.Command.declaration, ``Lean.Parser.Command.«section», ``Lean.Parser.Command.«namespace»,
  ``Lean.Parser.Command.«end», ``Lean.Parser.Command.«open», ``Lean.Parser.Command.«variable»,
  ``Lean.Parser.Command.«universe», ``Lean.Parser.Command.«omit», ``Lean.Parser.Command.«include»,
  ``Lean.Parser.Command.«export», ``Lean.Parser.Command.«set_option»,
  ``Lean.Parser.Command.moduleDoc, ``Lean.Parser.Command.«mutual», ``Lean.Parser.Command.«attribute»,
  ``Lean.Parser.Command.«notation», ``Lean.Parser.Command.«mixfix», ``Lean.Parser.Command.«syntax»,
  ``Lean.Parser.Command.syntaxAbbrev, ``Lean.Parser.Command.syntaxCat, ``Lean.Parser.Command.«macro»,
  ``Lean.Parser.Command.«macro_rules», ``Lean.Parser.Command.«elab», ``Lean.Parser.Command.«elab_rules»,
  ``Lean.Parser.Command.grindPattern, ``Lean.Parser.Command.eoi]

/-- Whether elaborating `stx` cannot observe the proof of an earlier theorem, so that an edit inside that
proof leaves the command's result as it was. Commands not known to be blind are taken to see:
`#print axioms`, `#guard_msgs`, `#eval`, `run_cmd`, a project's own commands. So is an `attribute` command
that adds `to_additive` or `to_dual`, which translate an existing theorem's proof. -/
partial def blindToProofs (stx : Syntax) : Bool :=
  if stx.getKind == ``Lean.Parser.Command.in then
    blindToProofs stx[0] && blindToProofs stx[2]
  else if stx.getKind == ``Lean.Parser.Command.«attribute» then
    (stx.find? fun s => s.isAtom && ["to_additive", "to_dual"].contains s.getAtomVal).isNone
  else
    proofBlindKinds.contains stx.getKind || (stx[1][0].isAtom && stx[1][0].getAtomVal == "lemma")

/-- The text of a proof command before its body: modifiers, `include … in`, name and statement. -/
def proofHeaderOf (text : String) (stx : Syntax) : Option String := do
  let body ← proofBody? stx
  let start ← stx.getPos?
  let bodyStart ← body.getPos?
  return sliceBytes text start.byteIdx bodyStart.byteIdx

/-- The constants `after` adds over `before` that a later command can refer to. Aux lemmas
(`foo._proof_1_1` from `grind`, `omega`, `decide +kernel`), matchers (`foo.match_1`) and equation
lemmas are left out: they are named after their parent declaration or derived again on demand, and
whether a proof makes them changes with every proof edit. -/
def addedConstants (before after : Environment) : Array (Name × ConstantInfo) := Id.run do
  let mut out := #[]
  for (n, ci) in after.toKernelEnv.constants.map₂.toList do
    if !before.contains n && !((privateToUserName? n).getD n).isInternalDetail && !isReservedName after n then
      out := out.push (n, ci)
  return out

/-- Same names, kinds, universe parameters and types; the same values except for theorems, whose
proofs later commands cannot observe through elaboration. -/
def sameInterface (a b : Array (Name × ConstantInfo)) : Bool :=
  let kind : ConstantInfo → Nat
    | .axiomInfo _ => 0 | .defnInfo _ => 1 | .thmInfo _ => 2 | .opaqueInfo _ => 3
    | .quotInfo _ => 4 | .inductInfo _ => 5 | .ctorInfo _ => 6 | .recInfo _ => 7
  a.size == b.size && a.all fun (n, ci) =>
    match b.find? (·.1 == n) with
    | none => false
    | some (_, cj) =>
      kind ci == kind cj && ci.levelParams == cj.levelParams && ci.type == cj.type &&
        (ci.isTheorem || ci.value? (allowOpaque := true) == cj.value? (allowOpaque := true))

def countNewlines (s : String) : Nat := s.foldl (fun n c => if c == '\n' then n + 1 else n) 0

def shiftDiag (dLine : Int) (d : DiagEntry) : DiagEntry :=
  { d with line := (d.line + dLine).toNat, endLine := (d.endLine + dLine).toNat }

def CmdCheckpoint.shift (cp : CmdCheckpoint) (dByte dLine : Int) : CmdCheckpoint :=
  { cp with
    startByte := (cp.startByte + dByte).toNat
    endByte := (cp.endByte + dByte).toNat
    endLine := (cp.endLine + dLine).toNat
    parserAfter := { cp.parserAfter with pos := ⟨(cp.parserAfter.pos.byteIdx + dByte).toNat⟩ }
    diags := cp.diags.map (shiftDiag dLine) }

def matchPrefix (fullText : String) (hdrEndByte : Nat) (cps : Array CmdCheckpoint) : Nat := Id.run do
  let totalBytes := fullText.utf8ByteSize
  let mut k := 0
  let mut expectedStart := hdrEndByte
  for cp in cps do
    if cp.startByte != expectedStart then
      break
    if cp.endByte > totalBytes then
      break
    if cp.isTerminal && cp.endByte != totalBytes then
      break
    if sliceBytes fullText cp.startByte cp.endByte != cp.cmdSlice then
      break
    expectedStart := cp.endByte
    k := k + 1
  return k

/-- After re-elaborating command `k` (`fresh`), the old checkpoints after it still hold when the edit
stayed inside the body of one `theorem`/`lemma`/`example`: the rest of the file is byte-identical, the
command's header is unchanged, it declares the same constants with the same statements, and no later
command can observe a proof (`blindToProofs`; `#print axioms` can). They are returned shifted to the new
positions and with `staleProofs`: their environments hold the proof as it was before the edit. -/
def spliceAfterProofEdit (old : FileCache) (k : Nat) (fullText : String) (before : Environment)
    (fresh : CmdCheckpoint) : Option (Array CmdCheckpoint) := do
  let oldCp ← old.cps[k]?
  guard (k + 1 < old.cps.size)
  let oldSize := old.text.utf8ByteSize
  let newSize := fullText.utf8ByteSize
  guard (oldCp.startByte == fresh.startByte)
  let dByte : Int := fresh.endByte - oldCp.endByte
  guard ((newSize : Int) - oldSize == dByte)
  guard (sliceBytes old.text oldCp.endByte oldSize == sliceBytes fullText fresh.endByte newSize)
  let oldHdr ← oldCp.proofHeader?
  let newHdr ← fresh.proofHeader?
  guard (oldHdr == newHdr)
  guard (sameInterface (addedConstants before fresh.stateAfter.env) (addedConstants before oldCp.stateAfter.env))
  guard ((old.cps.extract (k + 1) old.cps.size).all (·.blindToProofs))
  let dLine : Int := countNewlines fresh.cmdSlice - countNewlines oldCp.cmdSlice
  return (old.cps.extract (k + 1) old.cps.size).map fun cp => { cp.shift dByte dLine with staleProofs := true }

/-- The command holding a `goals`/`try` target, elaborated in the parent with info trees. Requests
at any line of the same unchanged command, from the same checkpoint, reuse it. -/
structure TargetElab where
  relPath   : String
  prevId    : Nat
  startByte : Nat
  cmdSlice  : String
  envBefore : Environment
  trees     : List InfoTree
  diags     : Array DiagEntry
  startLine : Nat
  endLine   : Nat

/-- Elaborate the command at `pstate` into a checkpoint with a fresh id; also returns its info trees.
`staleProofs` is that of the checkpoint `cstate` comes from, which the new one inherits. -/
def elabCheckpoint (ictx : Parser.InputContext) (fullText : String) (pstate : Parser.ModuleParserState)
    (cstate : Command.State) (staleProofs : Bool) (nextId : IO.Ref Nat) : IO (CmdCheckpoint × List InfoTree) := do
  let startB := pstate.pos.byteIdx
  let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
  let endB := step.parserAfter.pos.byteIdx
  let id ← nextId.modifyGet fun n => (n, n + 1)
  let cp : CmdCheckpoint := {
    id, startByte := startB, endByte := endB
    endLine := (ictx.fileMap.toPosition step.parserAfter.pos).line
    cmdSlice := sliceBytes fullText startB endB
    parserAfter := step.parserAfter
    stateAfter := cleanStateForCache step.stateAfter
    diags := step.diags
    isTerminal := step.isTerm
    proofHeader? := proofHeaderOf fullText step.stx
    blindToProofs := blindToProofs step.stx
    staleProofs }
  return (cp, step.trees)

def TargetElab.ofCheckpoint (ictx : Parser.InputContext) (relPath : String) (prevId : Nat)
    (envBefore : Environment) (cp : CmdCheckpoint) (trees : List InfoTree) : TargetElab :=
  { relPath, prevId, startByte := cp.startByte, cmdSlice := cp.cmdSlice, envBefore, trees, diags := cp.diags
    startLine := (ictx.fileMap.toPosition ⟨cp.startByte⟩).line, endLine := cp.endLine }

structure SyncResult where
  cps        : Array CmdCheckpoint
  prefixKept : Nat
  added      : Nat
  reused     : Nat
  /-- `cps` has a checkpoint for every command of the version its prefix came from. -/
  extendsBase : Bool
  /-- The first new command with an error, else the first new command, with its info trees. -/
  target?    : Option TargetElab

/-- Bring a file's checkpoints up to date with `fullText`: keep the longest unchanged prefix of any
cached version, splice a version's old suffix after a proof-only edit, and elaborate the rest in the
parent. With `stopBeforeLine? = some L` it stops before the command holding line `L` (the first whose
successor starts after `L`); otherwise before the last command, so edits there run in a forked child
without growing the parent.

No command that can observe a proof runs on a state with `staleProofs`, here or in what the caller runs
from the result (its child, the tail job, a `goals`/`try` target): before one would, the checkpoints from
the first such state on are dropped and elaborated again. -/
def syncCheckpoints
    (ictx : Parser.InputContext)
    (fullText relPath : String)
    (hdrParser : Parser.ModuleParserState)
    (baseCmdState : Command.State)
    (versions : Array FileCache)
    (stopBeforeLine? : Option Nat)
    (allowSplice : Bool)
    (nextId : IO.Ref Nat) : IO SyncResult := do
  let matched := versions.map fun v => (v, matchPrefix fullText hdrParser.pos.byteIdx v.cps)
  let k := matched.foldl (fun m (_, kv) => max m kv) 0
  let base := ((matched.find? (·.2 == k)).map (·.1)).getD { text := "", cps := #[] }
  let mut cps := base.cps.extract 0 k
  let anchor := cps.back?.map (·.id)
  let mut spliceFrom := matched.filterMap fun (v, kv) =>
    if kv == k && (k == 0 || (v.cps[k - 1]?.map (·.id)) == anchor) then some v else none
  let mut pstate := (cps.back?.map (·.parserAfter)).getD hdrParser
  let mut cstate := (cps.back?.map (·.stateAfter)).getD baseCmdState
  let mut kept := k
  let mut added := 0
  let mut reused := 0
  let mut target? : Option TargetElab := none
  let mut targetHasErr := false
  while true do
    if let some targetL := stopBeforeLine? then
      -- The target is one of `cps` already, so no later command runs.
      if cps.back?.any (·.endLine > targetL) then
        break
    let (stx, pNext, parseMsgs) := peekNextCommand ictx pstate cstate
    if Parser.isTerminalCommand stx then
      break
    let stale := cps.back?.any (·.staleProofs)
    -- `stx` runs on this state, here or once the caller has the result. After a parse error, the child
    -- of a check or lookup runs every later command on it too.
    if stale && (!blindToProofs stx || (parseMsgs.hasErrors && stopBeforeLine?.isNone)) then
      cps := cps.extract 0 ((cps.findIdx? (·.staleProofs)).getD cps.size)
      pstate := (cps.back?.map (·.parserAfter)).getD hdrParser
      cstate := (cps.back?.map (·.stateAfter)).getD baseCmdState
      kept := min kept cps.size
      added := cps.size - kept
      reused := 0
      spliceFrom := #[]
      if added == 0 then
        target? := none
        targetHasErr := false
      continue
    if parseMsgs.hasErrors then
      break
    match stopBeforeLine? with
    | some targetL =>
      if (ictx.fileMap.toPosition pNext.pos).line > targetL then
        break
    | none =>
      let (stx2, _, _) := peekNextCommand ictx pNext cstate
      if Parser.isTerminalCommand stx2 then
        break
    let prevId := (cps.back?.map (·.id)).getD 0
    let (cp, trees) ← elabCheckpoint ictx fullText pstate cstate stale nextId
    let hasErr := cp.diags.any (·.severity == "error")
    if target?.isNone || (hasErr && !targetHasErr) then
      target? := some (TargetElab.ofCheckpoint ictx relPath prevId cstate.env cp trees)
      targetHasErr := hasErr
    let first := added == 0
    cps := cps.push cp
    added := added + 1
    let mut last := cp
    if first && allowSplice then
      if let some rest := spliceFrom.findSome? (spliceAfterProofEdit · k fullText cstate.env cp) then
        cps := cps ++ rest
        reused := rest.size
        last := rest.back?.getD cp
    pstate := last.parserAfter
    cstate := last.stateAfter
    if last.isTerminal then
      break
  return { cps, prefixKept := kept, added, reused, extendsBase := k == base.cps.size, target? }

/-- The last command of a checked file, which the check child elaborated. After that child exits
normally, the parent elaborates the command as well while the agent reads the result: the next check
reuses it, and it becomes the `goals`/`try` target. -/
structure TailJob where
  pid      : UInt32
  forkedAt : Nat
  relPath  : String
  text     : String
  ictx     : Parser.InputContext
  pstate   : Parser.ModuleParserState
  cstate   : Command.State
  prevId   : Nat
  /-- That of the checkpoint `cstate` comes from. -/
  staleProofs : Bool

/-- Elaborate a tail job's command, if exactly one command is left before the end of the file. -/
def elabTail (job : TailJob) (nextId : IO.Ref Nat) : IO (Option (CmdCheckpoint × List InfoTree)) := do
  let (stx, pNext, msgs) := peekNextCommand job.ictx job.pstate job.cstate
  if Parser.isTerminalCommand stx || msgs.hasErrors then
    return none
  let (stx2, _, _) := peekNextCommand job.ictx pNext job.cstate
  unless Parser.isTerminalCommand stx2 do
    return none
  return some (← elabCheckpoint job.ictx job.text job.pstate job.cstate job.staleProofs nextId)

/-! ## Tactic & Goal Extraction for `GOALS` and `TRY` -/

structure TacticCandidate where
  info        : TacticInfo
  ctx         : ContextInfo
  rootGoals   : List MVarId
  startLine   : Nat
  startCol    : Nat
  endLine     : Nat
  endCol      : Nat
  isSorry     : Bool
  substantive : Bool

def collectCandidates (trees : List InfoTree) : Array TacticCandidate := Id.run do
  let mut out : Array TacticCandidate := #[]
  for t in trees do
    for (i, ctx, rootGs) in t.findTacticNodes do
      let (p0, p1) := ctx.fileMap.stxRange i.stx
      out := out.push {
        info := i
        ctx := ctx
        rootGoals := rootGs
        startLine := p0.line
        startCol := p0.column
        endLine := p1.line
        endCol := p1.column
        isSorry := i.stx.isSorryTactic
        substantive := i.isSubstantive
      }
  return out

def pickCandidate (cands : Array TacticCandidate) (line : Nat) (col? : Option Nat) :
    Option TacticCandidate := Id.run do
  -- 1. Explicit `sorry` tactic on `line` with open goals
  for c in cands do
    if c.isSorry && !c.info.goalsBefore.isEmpty && c.startLine <= line && line <= c.endLine then
      if match col? with | none => true | some col => c.startCol <= col && col <= c.endCol + 1 then
        return some c
  -- 2. Substantive tactic starting on `line` (respecting `col?` if given)
  let mut bestSameLine : Option TacticCandidate := none
  for c in cands do
    if c.substantive && c.startLine == line && !c.info.goalsBefore.isEmpty then
      let okCol := match col? with
        | none => true
        | some col => c.startCol <= col && col <= (if c.endLine == line then c.endCol + 1 else 1000000)
      if okCol then
        match bestSameLine with
        | none => bestSameLine := some c
        | some prev =>
          -- Prefer outermost substantive tactic starting at earliest column on `line` (or closest to `col`)
          if col?.isSome then
            let spanCur := (c.endLine - c.startLine) * 10000 + (c.endCol - c.startCol)
            let spanPrev := (prev.endLine - prev.startLine) * 10000 + (prev.endCol - prev.startCol)
            if spanCur < spanPrev then bestSameLine := some c
          else if c.startCol < prev.startCol then
            bestSameLine := some c
  if bestSameLine.isSome then
    return bestSameLine
  -- 3. Any tactic starting on `line` with open goals
  for c in cands do
    if c.startLine == line && !c.info.goalsBefore.isEmpty then
      return some c
  -- 4. Smallest enclosing tactic spanning `line` with open goals
  let mut bestSpan : Option (Nat × TacticCandidate) := none
  for c in cands do
    if c.startLine <= line && line <= c.endLine && !c.info.goalsBefore.isEmpty then
      let span := (c.endLine - c.startLine) * 100000 + (if c.endLine == c.startLine then c.endCol - c.startCol else 50000)
      match bestSpan with
      | none => bestSpan := some (span, c)
      | some (prevSpan, _) =>
        if span < prevSpan then bestSpan := some (span, c)
  if let some (_, c) := bestSpan then
    return some c
  -- 5. Fallback: first candidate with non-empty goalsBefore (e.g. when pointing at theorem signature line)
  for c in cands do
    if !c.info.goalsBefore.isEmpty then
      return some c
  return none

def formatGoalsBefore (c : TacticCandidate) : IO (Array String) := do
  let fmts ← c.info.goalState c.ctx
  return fmts.toArray.map (fun f => (toString f).trimAscii.toString)

def formatGoalsAfter (c : TacticCandidate) : IO (Array String) := do
  let fmts ← c.info.goalStateAfter c.ctx
  return fmts.toArray.map (fun f => (toString f).trimAscii.toString)

private def collectFVarsAux : Expr → NameSet
  | .fvar fvarId => NameSet.empty.insert fvarId.name
  | .app fm arg => (collectFVarsAux fm).merge (collectFVarsAux arg)
  | .lam _ binderType body _ => (collectFVarsAux binderType).merge (collectFVarsAux body)
  | .forallE _ binderType body _ => (collectFVarsAux binderType).merge (collectFVarsAux body)
  | .letE _ type value body _ => ((collectFVarsAux type).merge (collectFVarsAux value)).merge (collectFVarsAux body)
  | .mdata _ expr => collectFVarsAux expr
  | .proj _ _ struct => collectFVarsAux struct
  | _ => NameSet.empty

private def collectFVars (e : Expr) : MetaM (Array Expr) := do
  let names := collectFVarsAux e
  let mut fvars := #[]
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then
      continue
    if names.contains ldecl.fvarId.name then
      fvars := fvars.push (.fvar ldecl.fvarId)
  return fvars

private def abstractAllLambdaFVars (e : Expr) : MetaM Expr := do
  let mut e' := e
  while e'.hasFVar do
    let fvars ← collectFVars e'
    if fvars.isEmpty then
      break
    e' ← Meta.mkLambdaFVars fvars e'
  return e'

/-- Kernel-verify `snap.rootGoals` via `addDecl` when closing a single root goal. -/
def checkRootGoalKernel (snap : REPL.ProofSnapshot) : IO String := do
  let (res, _) ← snap.runMetaM do
    match snap.rootGoals with
    | [goalId] =>
      goalId.withContext do
        match snap.metaState.mctx.getExprAssignmentCore? goalId with
        | none => return "Error: Goal not assigned"
        | some pf =>
          let pf ← instantiateMVars pf
          let pft ← Meta.inferType pf >>= instantiateMVars
          let expectedType ← Meta.inferType (mkMVar goalId) >>= instantiateMVars
          unless (← Meta.isDefEq pft expectedType) do
            return s!"Error: proof has type {pft} but root goal has type {expectedType}"
          -- Abstraction takes binder types from the local context, which can hold assigned but
          -- uninstantiated universe metavariables; the kernel rejects those.
          let pf ← instantiateMVars (← abstractAllLambdaFVars pf)
          let pft ← Meta.inferType pf >>= instantiateMVars
          if pf.hasExprMVar then
            return "Incomplete: contains metavariable(s)"
          if pf.hasLevelMVar || pft.hasLevelMVar then
            return "Incomplete: universe level(s) left unassigned"
          let usedLevels := collectLevelParams {} pft
          let usedLevels := collectLevelParams usedLevels pf
          let decl := Declaration.defnDecl {
            name := Name.anonymous
            type := pft
            value := pf
            levelParams := usedLevels.params.toList
            hints := ReducibilityHints.opaque
            safety := DefinitionSafety.safe
          }
          try
            let _ ← addDecl decl
          catch ex =>
            return s!"Error: kernel type check failed: {← ex.toMessageData.toString}"
          if pf.hasSorry then
            return "Incomplete: contains sorry"
          return "Completed"
    | _ =>
      return "Completed"
  return res

/-- Check whether every goal in `targetGoals` was assigned without `sorry` (and without unassigned child mvars). -/
def verifyClosedSubgoals (snap : REPL.ProofSnapshot) (targetGoals : List MVarId) : IO (Bool × String) := do
  let (res, _) ← snap.runMetaM do
    for g in targetGoals do
      match snap.metaState.mctx.getExprAssignmentCore? g with
      | none => return (false, "goal metavariable remained unassigned")
      | some pf =>
        let pf ← instantiateMVars pf
        if pf.hasSorry then
          return (false, "proof contains sorry")
        if pf.hasExprMVar then
          return (false, "proof contains unassigned metavariable(s)")
    return (true, "closed")
  return res

/-! ## Child Execution Routines -/

def writeResponse (respPath : System.FilePath) (out : Json) : IO Unit := do
  let tmp := respPath.withExtension "tmp"
  IO.FS.writeFile tmp (toString out ++ "\n")
  IO.FS.rename tmp respPath

def runCheckChild
    (ictx : Parser.InputContext)
    (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State)
    (prefixDiags : Array DiagEntry)
    (respPath : System.FilePath) : IO Unit := do
  leanboostResetTaskManager
  let t0 ← IO.monoNanosNow
  let mut pstate := pstate0
  let mut cstate := cstate0
  let mut allDiags := prefixDiags
  let mut steps := 0
  while true do
    let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
    allDiags := allDiags ++ step.diags
    pstate := step.parserAfter
    cstate := cleanStateForCache step.stateAfter
    steps := steps + 1
    if step.isTerm then
      break
  let t1 ← IO.monoNanosNow
  let hasErr := allDiags.any (fun d => d.severity == "error")
  writeResponse respPath <| Json.mkObj [
    ("ok", Json.bool (!hasErr)),
    ("has_errors", Json.bool hasErr),
    ("child_steps", toJson steps),
    ("child_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("diagnostics", Json.arr (allDiags.map DiagEntry.encodeJson))
  ]
  leanboostExitNow 0

def elaborateTarget (ictx : Parser.InputContext) (fullText relPath : String) (prevId : Nat)
    (pstate : Parser.ModuleParserState) (cstate : Command.State) (staleProofs : Bool) (nextId : IO.Ref Nat) :
    IO (Option TargetElab) := do
  let (stx, _, _) := peekNextCommand ictx pstate cstate
  if Parser.isTerminalCommand stx then
    return none
  let (cp, trees) ← elabCheckpoint ictx fullText pstate cstate staleProofs nextId
  return some (TargetElab.ofCheckpoint ictx relPath prevId cstate.env cp trees)

def runGoalsChild (target : TargetElab) (targetLine : Nat) (targetCol? : Option Nat)
    (respPath : System.FilePath) : IO Unit := do
  leanboostResetTaskManager
  let t0 ← IO.monoNanosNow
  let cands := collectCandidates target.trees
  let out ← match pickCandidate cands targetLine targetCol? with
    | none =>
      pure <| Json.mkObj [
        ("ok", Json.bool false),
        ("cmd_start_line", toJson target.startLine),
        ("cmd_end_line", toJson target.endLine),
        ("error", Json.str s!"No tactic goal state at line {targetLine} (command spans lines {target.startLine}-{target.endLine})"),
        ("diagnostics", Json.arr (target.diags.map DiagEntry.encodeJson))
      ]
    | some cand => do
      let gBefore ← formatGoalsBefore cand
      let gAfter ← formatGoalsAfter cand
      let tacStr := Format.pretty (← cand.info.pp cand.ctx)
      let t1 ← IO.monoNanosNow
      pure <| Json.mkObj [
        ("ok", Json.bool true),
        ("line", toJson cand.startLine),
        ("col", toJson cand.startCol),
        ("end_line", toJson cand.endLine),
        ("end_col", toJson cand.endCol),
        ("is_sorry", Json.bool cand.isSorry),
        ("tactic", Json.str tacStr),
        ("goals_before", Json.arr (gBefore.map Json.str)),
        ("goals_after", Json.arr (gAfter.map Json.str)),
        ("elab_ms", toJson ((t1 - t0).toFloat / 1000000.0))
      ]
  writeResponse respPath out
  leanboostExitNow 0

/-- Parse a tactic or tactic sequence (`t1; t2`, multi-line blocks, or a single tactic) with exact positions. -/
def parseTacticSeq (env : Environment) (opts : Options) (input : String) (fileName := "<try>") :
    Except String Syntax :=
  let p := Parser.andthenFn Parser.whitespace Parser.Tactic.tacticSeq.fn
  let ictx := Parser.mkInputContext input fileName
  let s := p.run ictx { env, options := opts } (Parser.getTokenTable env) (Parser.mkParserState input)
  if !s.allErrors.isEmpty then
    Except.error (s.toErrorMsg ictx)
  else if ictx.atEnd s.pos then
    Except.ok s.stxStack.back
  else
    Except.error ((s.mkError "end of input").toErrorMsg ictx)

/-- A block copied out of the file: a bare first line, then lines at the file's own indentation. -/
def tryLooksFileIndented (src : String) (col : Nat) : Bool :=
  let indent (l : String) := (l.toList.takeWhile (· == ' ')).length
  match src.splitOn "\n" with
  | first :: rest@(_ :: _) => indent first == 0 && rest.all (fun l => l.all Char.isWhitespace || indent l ≥ col)
  | _ => false

/-- Run `tacticSrc` on the goals of `snap`. Error messages stay in the result: `Tactic.tryCatch` does not
roll back the message log, unlike `TacticM`'s backtracking `catch`, and an `abortTactic` only follows an
error that was already logged.

Agents write a multi-line block either relative to its first line or copied from the file, with only the
first line unindented; the second form parses only once the first line sits at `startCol`. The result says
whether that indent was added: then positions are file columns on every line, otherwise line 1 is relative. -/
def runTryTactic (snap : REPL.ProofSnapshot) (tacticSrc : String) (startCol : Nat) :
    IO (REPL.ProofSnapshot × Bool × Bool) := do
  let indented := ("".pushn ' ' startCol) ++ tacticSrc
  let variants :=
    if startCol == 0 then [(tacticSrc, false)]
    else if tryLooksFileIndented tacticSrc startCol then [(indented, true), (tacticSrc, false)]
    else [(tacticSrc, false), (indented, true)]
  let mut firstErr : Option String := none
  let mut chosen : Option (String × Bool × Syntax) := none
  for (src, pre) in variants do
    match parseTacticSeq snap.coreState.env snap.coreContext.options src "<try>" with
    | .ok stx => chosen := some (src, pre, stx); break
    | .error e => if firstErr.isNone then firstErr := some e
  let some (src, prefixed, stx) := chosen | throw (IO.userError (firstErr.getD "empty tactic"))
  let snap := { snap with coreContext := { snap.coreContext with fileName := "<try>", fileMap := FileMap.ofString src } }
  -- `withOptions`, not a new context: it keeps the context's option-derived fields in step on every Lean version
  -- leanboost supports (4.36 added fields that `{ ctx with options }` leaves stale).
  let tryOpts (o : Options) := o.setBool `warningAsError false |>.setBool `linter.all false
  let (failed, snap') ← snap.runTacticM <| withOptions tryOpts <|
    Tactic.tryCatch (do Term.withoutErrToSorry (Tactic.evalTactic stx); pure false) fun ex => do
      unless isAbortTacticException ex do
        logException ex
      pure true
  return (snap', failed, prefixed)

/-- `tacticSrc` positions as file positions: its first line starts where the replaced tactic does, unless
`runTryTactic` already indented it there. -/
def tryDiagToFile (cand : TacticCandidate) (prefixed : Bool) (d : DiagEntry) : DiagEntry :=
  let lineOf (l : Nat) := cand.startLine + (max l 1) - 1
  let colOf (l c : Nat) := if l ≤ 1 && !prefixed then cand.startCol + c else c
  { d with line := lineOf d.line, col := colOf d.line d.col, endLine := lineOf d.endLine, endCol := colOf d.endLine d.endCol }

def runTryChild (target : TargetElab) (targetLine : Nat) (targetCol? : Option Nat) (tacticSrc : String)
    (respPath : System.FilePath) : IO Unit := do
  leanboostResetTaskManager
  let t0 ← IO.monoNanosNow
  let elapsed : IO Float := do return ((← IO.monoNanosNow) - t0).toFloat / 1000000.0
  let cands := collectCandidates target.trees
  let out ← match pickCandidate cands targetLine targetCol? with
    | none =>
      pure <| Json.mkObj [
        ("ok", Json.bool false),
        ("status", Json.str "error"),
        ("error", Json.str s!"No tactic goal state at line {targetLine} (command spans lines {target.startLine}-{target.endLine})"),
        ("diagnostics", Json.arr (target.diags.map DiagEntry.encodeJson))
      ]
    | some cand => do
      let gBefore ← formatGoalsBefore cand
      let ctx' := { cand.ctx with mctx := cand.info.mctxBefore, ngen := cand.ctx.ngen.mkChild.1 }
      let snap ← REPL.ProofSnapshot.create ctx' none (some target.envBefore) cand.info.goalsBefore cand.rootGoals
      try
        let (snap', failed, prefixed) ← runTryTactic snap tacticSrc cand.startCol
        let mut msgDiags : Array DiagEntry := #[]
        for m in snap'.newMessages (some snap) do
          msgDiags := msgDiags.push (tryDiagToFile cand prefixed (← messageToDiag m))
        let hasErr := failed || msgDiags.any (fun d => d.severity == "error")
        let remGoals := (← snap'.ppGoals).toArray.map (fun f => (toString f).trimAscii.toString)
        let common := [
          ("line", toJson cand.startLine),
          ("col", toJson cand.startCol),
          ("goals_before", Json.arr (gBefore.map Json.str)),
          ("diagnostics", Json.arr (msgDiags.map DiagEntry.encodeJson))]
        if hasErr then
          pure <| Json.mkObj ([("ok", Json.bool false), ("status", Json.str "error")] ++ common ++
            [("elab_ms", toJson (← elapsed))])
        else if remGoals.isEmpty then
          let (closedOk, reason) ← verifyClosedSubgoals snap' cand.info.goalsBefore
          -- A tactic that closes the whole theorem also goes through the kernel, as the REPL does.
          let kernelStatus ← if closedOk && cand.info.goalsBefore == cand.rootGoals then
            checkRootGoalKernel snap'
          else
            pure (if closedOk then "Completed" else reason)
          let isClean := closedOk && (kernelStatus == "Completed")
          pure <| Json.mkObj ([
            ("ok", Json.bool isClean),
            ("status", Json.str (if isClean then "proved" else "error")),
            ("proof_status", Json.str kernelStatus),
            ("goals_after", Json.arr #[])] ++ common ++ [("elab_ms", toJson (← elapsed))])
        else
          pure <| Json.mkObj ([
            ("ok", Json.bool true),
            ("status", Json.str "ok"),
            ("goals_after", Json.arr (remGoals.map Json.str))] ++ common ++ [("elab_ms", toJson (← elapsed))])
      catch ex =>
        pure <| Json.mkObj [
          ("ok", Json.bool false),
          ("status", Json.str "error"),
          ("line", toJson cand.startLine),
          ("goals_before", Json.arr (gBefore.map Json.str)),
          ("error", Json.str (ex.toString.trimAscii.toString)),
          ("elab_ms", toJson (← elapsed))
        ]
  writeResponse respPath out
  leanboostExitNow 0

private def elabLookupOnce (env : Environment) (src : String) :
    IO (Bool × Array Json × Array DiagEntry) := do
  let ictx := Parser.mkInputContext src "<lookup>"
  let opts := ({} : Options).setBool `Elab.async false |>.setBool `relaxedAutoImplicit false
  let st ← IO.processCommands ictx {} (Command.mkState env {} opts)
  let msgs := st.commandState.messages
  let mut diags : Array DiagEntry := #[]
  for m in msgs.toList do
    diags := diags.push (← messageToDiag m)
  let hasErr := diags.any (fun d => d.severity == "error")
  let postEnv := st.commandState.env
  let mut thms : Array Json := #[]
  if !hasErr then
    for (name, ci) in postEnv.toKernelEnv.constants.map₂.toList do
      if !env.contains name then
        if let .thmInfo tv := ci then
          let userName := privateToUserName name
          if !userName.isInternalDetail then
            let nk := NormStmt.computeNormKey tv.levelParams tv.type
            let nks := NormStmt.computeNormKeysAnyLevelOrder tv.levelParams tv.type
            thms := thms.push <| Json.mkObj [
              ("decl_name", Json.str userName.toString),
              ("norm_key", Json.str nk),
              ("norm_keys", Json.arr (nks.map Json.str)),
              ("level_params", Json.arr (tv.levelParams.toArray.map (Json.str ∘ Name.toString)))
            ]
  return (!hasErr && !thms.isEmpty, thms, diags)

/-- Elaborate the lookup statement `src` in `env` and write the answer. -/
def answerLookup (env : Environment) (usedFileEnv : Bool) (src : String) (respPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let (ok, thms, diags) ← elabLookupOnce env src
  let hasErr := diags.any (fun d => d.severity == "error")
  let t1 ← IO.monoNanosNow
  let out := Json.mkObj [
    ("ok", Json.bool ok),
    ("has_errors", Json.bool hasErr),
    ("used_file_env", Json.bool usedFileEnv),
    ("elab_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("theorems", Json.arr thms),
    ("diagnostics", Json.arr (diags.map DiagEntry.encodeJson))
  ]
  writeResponse respPath out
  leanboostExitNow 0

/-- A lookup against the worker's imports alone. -/
def runLookupChild (baseEnv : Environment) (src : String) (respPath : System.FilePath) : IO Unit := do
  leanboostResetTaskManager
  answerLookup baseEnv false src respPath

/-- A lookup against the file as it is on disk: the parent has brought its checkpoints up to date, and the
commands after the last one are elaborated here, so the statement sees every declaration of the file. -/
def runLookupInFileChild (ictx : Parser.InputContext) (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State) (src : String) (respPath : System.FilePath) : IO Unit := do
  leanboostResetTaskManager
  let mut pstate := pstate0
  let mut cstate := cstate0
  while true do
    let step ← stepOneCommand ictx pstate cstate (enableInfo := false)
    pstate := step.parserAfter
    cstate := step.stateAfter
    if step.isTerm then
      break
  answerLookup cstate.env true src respPath

private partial def cloneName : Name → Name
  | .anonymous => .anonymous
  | .str p s => Name.str (cloneName p) (if s.isEmpty then "" else String.fromUTF8! s.toUTF8)
  | .num p n => Name.num (cloneName p) n

private def cloneImports (imps : Array Import) : Array Import := Id.run do
  let mut out : Array Import := Array.mkEmpty imps.size
  for i in imps do
    out := out.push {
      module := cloneName i.module
      importAll := i.importAll
      isExported := i.isExported
      isMeta := i.isMeta
    }
  return out

@[noinline]
private unsafe def loadAndCloneHeader (mFile : System.FilePath) : IO (Bool × Array Import × CompactedRegion) := do
  let (md, reg) ← readModuleData mFile
  let isMod := md.isModule
  let imps := cloneImports md.imports
  return (isMod, imps, reg)

@[noinline]
private unsafe def loadAndCloneParts (fnames : Array System.FilePath) : IO (Array Import × Array CompactedRegion) := do
  let parts ← readModuleDataParts fnames
  let mut imps : Array Import := #[]
  let mut regs : Array CompactedRegion := #[]
  for (md, reg) in parts do
    imps := imps ++ cloneImports md.imports
    regs := regs.push reg
  return (imps, regs)

private unsafe def readHeaderOnly (mFile : System.FilePath) : IO (Bool × Array Import) := do
  let (isMod, imps, reg) ← loadAndCloneHeader mFile
  reg.free
  return (isMod, imps)

private unsafe def readPartsImportsOnly (fnames : Array System.FilePath) : IO (Array Import) := do
  let (imps, regs) ← loadAndCloneParts fnames
  for reg in regs.reverse do
    reg.free
  return imps

private structure ModImportNeed where
  mFile        : System.FilePath
  isMod        : Bool
  importAll    : Bool
  needsData    : Bool
  needsIRTrans : Bool
  needsIR      : Bool
  imports      : Array Import
  privLoaded   : Bool

/-- Build an explicit `NameMap ImportArtifacts` for `module` headers following `Lean.importModulesCore`'s
exact import-level lattice, so `.olean.private` (~60% of mapped bytes) is omitted unless an `import all`
chain reaches a module. -/
unsafe def buildImportArts (hdr : HeaderSyntax) : IO (NameMap ImportArtifacts) := do
  if !hdr.isModule then
    return {}
  let mapRef ← IO.mkRef ({} : Std.HashMap Name ModImportNeed)
  let rec visit (imps : Array Import) (parentImportAll parentNeedsData parentNeedsIRTrans : Bool) : IO Unit := do
    for i in imps do
      let needsData := parentNeedsData && (i.isExported || parentImportAll)
      let importAll := parentImportAll && i.importAll
      let needsIRTrans := parentNeedsIRTrans || (needsData && i.isMeta)
      let needsIR := needsIRTrans || importAll
      if !needsData && !needsIR then
        continue
      match (← mapRef.get)[i.module]? with
      | some prev =>
        let importAll' := importAll || prev.importAll
        let needsData' := needsData || prev.needsData
        let needsIRTrans' := needsIRTrans || prev.needsIRTrans
        let needsIR' := needsIR || prev.needsIR
        if importAll' == prev.importAll && needsData' == prev.needsData &&
            needsIRTrans' == prev.needsIRTrans && needsIR' == prev.needsIR then
          continue
        let mut isMod := prev.isMod
        let mut nextImports := prev.imports
        let mut privLoaded := prev.privLoaded
        if needsData' && !prev.needsData then
          let (im, ci) ← readHeaderOnly prev.mFile
          isMod := im
          nextImports := ci
        if importAll' && isMod && !privLoaded then
          let sFile := OLeanLevel.server.adjustFileName prev.mFile
          let pFile := OLeanLevel.private.adjustFileName prev.mFile
          if (← sFile.pathExists) && (← pFile.pathExists) then
            nextImports ← readPartsImportsOnly #[prev.mFile, sFile, pFile]
            privLoaded := true
        mapRef.modify fun m => m.insert i.module {
          prev with
            isMod, importAll := importAll', needsData := needsData'
            needsIRTrans := needsIRTrans', needsIR := needsIR'
            imports := nextImports, privLoaded
        }
        if needsData' then
          visit nextImports importAll' needsData' needsIRTrans'
      | none =>
        let mFile? ← try
          let p ← findOLean i.module
          pure (if ← p.pathExists then some p else none)
        catch _ =>
          pure none
        let some mFile := mFile? | continue
        let mut isMod := true
        let mut childImps : Array Import := #[]
        let mut privLoaded := false
        if needsData then
          let (im, ci) ← readHeaderOnly mFile
          isMod := im
          childImps := ci
          if importAll && isMod then
            let sFile := OLeanLevel.server.adjustFileName mFile
            let pFile := OLeanLevel.private.adjustFileName mFile
            if (← sFile.pathExists) && (← pFile.pathExists) then
              childImps ← readPartsImportsOnly #[mFile, sFile, pFile]
              privLoaded := true
        mapRef.modify fun m => m.insert i.module {
          mFile, isMod, importAll, needsData, needsIRTrans, needsIR
          imports := childImps, privLoaded
        }
        if needsData then
          visit childImps importAll needsData needsIRTrans
  visit hdr.imports (parentImportAll := true) (parentNeedsData := true) (parentNeedsIRTrans := false)
  let mut arts : NameMap ImportArtifacts := {}
  for (mod, info) in (← mapRef.get).toList do
    let oleanArr : Array System.FilePath ←
      if !info.isMod then
        pure #[info.mFile]
      else if info.importAll then
        let sFile := OLeanLevel.server.adjustFileName info.mFile
        let pFile := OLeanLevel.private.adjustFileName info.mFile
        if (← sFile.pathExists) && (← pFile.pathExists) then
          pure #[info.mFile, sFile, pFile]
        else
          pure #[info.mFile]
      else
        pure #[info.mFile]
    let irArr : Array System.FilePath ←
      if info.needsIR then
        let irSig := info.mFile.withExtension "ir.sig"
        if ← irSig.pathExists then
          let ir := info.mFile.withExtension "ir"
          if ← ir.pathExists then pure #[irSig, ir] else pure #[irSig]
        else
          pure #[]
      else
        pure #[]
    arts := arts.insert mod (.ofArrays #[oleanArr, irArr])
  return arts

end LeanBoostSession

open LeanBoostSession

unsafe def main (_ : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution

  let headerFile ← match ← IO.getEnv "LEANBOOST_HEADER_FILE" with
    | some p => pure (System.FilePath.mk p)
    | none => throw <| IO.userError "LEANBOOST_HEADER_FILE is required"
  let headerSrc ← IO.FS.readFile headerFile
  let initFileName := (← IO.getEnv "LEANBOOST_FILE_NAME").getD "<header>"
  let mainModName := ((← IO.getEnv "LEANBOOST_MODULE_NAME").getD "").toName
  let pkgId? : Option PkgId := match ← IO.getEnv "LEANBOOST_PACKAGE" with
    | some p => if p.isEmpty then none else some p
    | none => none
  let rawOpts := match Json.parse ((← IO.getEnv "LEANBOOST_OPTIONS").getD "{}") with
    | .ok j => rawOptionsFromJson j
    | .error _ => {}

  let t0 ← IO.monoNanosNow
  let initCtx := Parser.mkInputContext headerSrc initFileName
  let (hdrStx, _, hdrParseMsgs) ← Parser.parseHeader initCtx
  let hdrStx : HeaderSyntax := hdrStx
  let baseSpec := makeHeaderSpec hdrStx
  let fullImports := (← IO.getEnv "LEANBOOST_FULL_IMPORTS") == some "1"
  let importArts ← if fullImports then pure ({} : NameMap ImportArtifacts) else buildImportArts hdrStx
  -- Native code comes only from `LD_PRELOAD` (see `local_engine.py`).
  let native := !((← IO.getEnv "LD_PRELOAD").getD "").isEmpty
  let hdrOpts := syncOpts rawOpts
  let initOpts := if native && hdrStx.isModule then Elab.inServer.set hdrOpts true else hdrOpts
  let (baseEnv, hdrElabMsgs) ← processHeader hdrStx.startPos hdrStx.imports hdrStx.isModule hdrOpts
    initOpts hdrParseMsgs initCtx mainModName pkgId? importArts hdrStx
  let parentOpts := syncOpts (← Language.Lean.reparseOptions rawOpts)
  let mut headerDiags : Array DiagEntry := #[]
  for m in hdrElabMsgs.toList do
    headerDiags := headerDiags.push (← messageToDiag m)
  let tImportDone ← IO.monoNanosNow

  -- Warm up core tactic discrimination & lookup trees on a throwaway state before sealing
  let warmSrc :=
    "example (a b : Nat) : a + b = b + a := by omega\n" ++
    "theorem _leanboost_warm (a b : Nat) (h : a = b) : b = a := by simp [h]\n"
  try
    let wCtx := Parser.mkInputContext warmSrc "<warmup>"
    discard <| IO.processCommands wCtx {} (Command.mkState baseEnv {} (probeOpts parentOpts))
  catch _ =>
    pure ()

  let marked0 ← leanboostMarkDeep baseEnv
  let sealed0 ← leanboostSealHeap
  leanboostResetTaskManager
  let pid ← IO.Process.getPID

  let readyJson := Json.mkObj [
    ("ready", Json.bool true),
    ("pid", toJson pid.toNat),
    ("is_module", Json.bool hdrStx.isModule),
    ("imports", toJson hdrStx.imports.size),
    ("import_ms", toJson ((tImportDone - t0).toFloat / 1000000.0)),
    -- `goals` and `try` replies carry only their command's diagnostics; a failed import shows here.
    ("header_errors", toJson ((headerDiags.filter (·.severity == "error")).map (·.message))),
    ("marked", toJson marked0),
    ("sealed", Json.bool sealed0)
  ]
  IO.println s!"READY {readyJson.compress}"
  (← IO.getStdout).flush

  let baseCmdState := cleanStateForCache (Command.mkState baseEnv {} parentOpts)
  let fileBaseState (modName : Name) : Command.State :=
    if modName.isAnonymous then baseCmdState
    else { baseCmdState with env := baseCmdState.env.setMainModule modName }
  let allowSplice := (← IO.getEnv "LEANBOOST_CHECK_EXACT") != some "1"
  let nextId ← IO.mkRef 1
  -- Per-file checkpoints, for up to 4 files sharing this import header
  -- Per file, the checkpoints of its last few versions, newest first; up to 4 files share this header.
  let maxVersions := 3
  let mut fileCaches : Std.HashMap String (Array FileCache) := {}
  let mut target? : Option TargetElab := none
  let mut tailJob? : Option TailJob := none
  -- A tail the check child took longer than this for is not elaborated again in the parent, which
  -- would hold up the next request for as long.
  let tailBudgetNs : Nat := 10_000_000_000
  let mut toMark : Array Environment := #[]
  let mut unsealedAdvances : Nat := 0
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let reply (j : Json) : IO Unit := do
    stdout.putStrLn j.compress
    stdout.flush

  while true do
    let rawLine ← stdin.getLine
    if rawLine.isEmpty then
      break
    let line := rawLine.trimAscii.toString
    if line.isEmpty then
      continue
    if line == "QUIT" then
      reply (Json.mkObj [("bye", Json.bool true)])
      break
    if line.startsWith "WAIT " then
      let cpid := (line.drop 5).trimAscii.toString.toNat!.toUInt32
      let st ← leanboostWaitpid cpid
      reply (Json.mkObj [("waited", toJson cpid.toNat), ("status", toJson st.toNat)])
      -- Work after the answer, while the agent reads it; skipped when the next request is already waiting.
      if let some job := tailJob? then
        if job.pid == cpid then
          tailJob? := none
          let ranNs := (← IO.monoNanosNow) - job.forkedAt
          if st == 0 && ranNs ≤ tailBudgetNs && !(← leanboostStdinReady) then
            let vs := fileCaches[job.relPath]?.getD #[]
            if let some v := vs[0]? then
              if v.text == job.text && ((v.cps.back?.map (·.id)).getD 0) == job.prevId then
                if let some (cp, trees) ← elabTail job nextId then
                  fileCaches := fileCaches.insert job.relPath (vs.set! 0 { v with cps := v.cps.push cp })
                  target? := some (TargetElab.ofCheckpoint job.ictx job.relPath job.prevId job.cstate.env cp trees)
                  toMark := toMark.push cp.stateAfter.env
                  unsealedAdvances := unsealedAdvances + 1
      if !toMark.isEmpty && !(← leanboostStdinReady) then
        discard <| leanboostMarkDeepAll toMark
        toMark := #[]
        if unsealedAdvances >= 8 then
          discard <| leanboostSealHeap
          unsealedAdvances := 0
      continue
    unless line.startsWith "CMD " do
      reply (Json.mkObj [("forked", Json.bool false), ("error", Json.str s!"unknown line {line}")])
      continue

    let reqTxt ← IO.FS.readFile (System.FilePath.mk (line.drop 4).trimAscii.toString)
    let reqJson ← match Json.parse reqTxt with
      | .ok j => pure j
      | .error e =>
        reply (Json.mkObj [("forked", Json.bool false), ("error", Json.str e)])
        continue
    let str (k : String) (dflt : String := "") : String := (reqJson.getObjValAs? String k).toOption.getD dflt
    let op := str "op"
    let respPath := System.FilePath.mk (str "resp_path")

    -- With a `file_path`, a lookup goes through the file's sync below, as a check does.
    if op == "lookup" && (str "file_path").isEmpty then
      let cpid ← leanboostFork
      if cpid == 0 then
        runLookupChild baseEnv (str "src") respPath
      reply (Json.mkObj [("forked", Json.bool true), ("pid", toJson cpid.toNat)])
      continue

    let filePath := str "file_path"
    let relPath := str "rel_path" filePath
    let fullText ← try
      IO.FS.readFile (System.FilePath.mk filePath)
    catch ex =>
      reply (Json.mkObj [("forked", Json.bool false), ("error", Json.str ex.toString)])
      continue

    let ictx := Parser.mkInputContext fullText relPath
    let (hdrCur, hdrParser, hdrParseMsgs) ← Parser.parseHeader ictx
    if hdrParseMsgs.hasErrors then
      let mut pdiags : Array DiagEntry := #[]
      for m in hdrParseMsgs.toList do
        pdiags := pdiags.push (← messageToDiag m)
      writeResponse respPath (Json.mkObj [
        ("ok", Json.bool false),
        ("has_errors", Json.bool true),
        ("diagnostics", Json.arr (pdiags.map DiagEntry.encodeJson))
      ])
      reply (Json.mkObj [("forked", Json.bool false), ("done", Json.bool true)])
      continue
    if makeHeaderSpec hdrCur != baseSpec then
      reply (Json.mkObj [("forked", Json.bool false), ("header_changed", Json.bool true)])
      continue

    let fileBase := fileBaseState (str "module_name").toName
    let versions := fileCaches[relPath]?.getD #[]
    let targetLine? : Option Nat :=
      if op == "goals" || op == "try" then (reqJson.getObjValAs? Nat "line").toOption else none
    let tSync ← IO.monoNanosNow
    let res ← syncCheckpoints ictx fullText relPath hdrParser fileBase versions targetLine? allowSplice nextId
    let tSynced ← IO.monoNanosNow
    -- A goals/try sync stops at its target. Stored as a version after an edit above the target, it
    -- would push out a version whose suffix the next check can still splice.
    let stored := targetLine?.isNone || res.reused > 0 || res.extendsBase
    if stored then
      if fileCaches.size >= 4 && !fileCaches.contains relPath then
        fileCaches := {}
      let older := (versions.filter (·.text != fullText)).extract 0 (maxVersions - 1)
      fileCaches := fileCaches.insert relPath (#[{ text := fullText, cps := res.cps }] ++ older)
    if res.added > 0 then
      if let some lastCp := res.cps.back? then
        toMark := toMark.push lastCp.stateAfter.env
      unsealedAdvances := unsealedAdvances + res.added
    if targetLine?.isNone then
      if let some t := res.target? then
        target? := some t
    let cps := res.cps
    let counts := [("cached_cmds", toJson res.prefixKept), ("added_cmds", toJson res.added),
      ("reused_cmds", toJson res.reused), ("sync_ms", toJson ((tSynced - tSync).toFloat / 1000000.0))]

    match op, targetLine? with
    | "check", _ =>
      let prefDiags := cps.foldl (fun acc cp => acc ++ cp.diags) headerDiags
      let pstateStart := (cps.back?.map (·.parserAfter)).getD hdrParser
      let cstateStart := (cps.back?.map (·.stateAfter)).getD fileBase
      let tFork ← IO.monoNanosNow
      let cpid ← leanboostFork
      if cpid == 0 then
        runCheckChild ictx pstateStart cstateStart prefDiags respPath
      if stored then
        tailJob? := some { pid := cpid, forkedAt := tFork, relPath, text := fullText, ictx
                           pstate := pstateStart, cstate := cstateStart, prevId := ((cps.back?.map (·.id)).getD 0)
                           staleProofs := cps.back?.any (·.staleProofs) }
      reply (Json.mkObj ([("forked", Json.bool true), ("pid", toJson cpid.toNat)] ++ counts))
    | "goals", some lineNo | "try", some lineNo =>
      -- The target is the first command that ends after `lineNo` (its successor starts later).
      let j := (cps.findIdx? (·.endLine > lineNo)).getD cps.size
      let prev? := if j == 0 then none else cps[j - 1]?
      let prevId := (prev?.map (·.id)).getD 0
      let pstate := (prev?.map (·.parserAfter)).getD hdrParser
      let cstate := (prev?.map (·.stateAfter)).getD fileBase
      let (_, pNext, _) := peekNextCommand ictx pstate cstate
      let startB := pstate.pos.byteIdx
      let slice := sliceBytes fullText startB pNext.pos.byteIdx
      let cached? := target?.filter fun t =>
        t.relPath == relPath && t.prevId == prevId && t.startByte == startB && t.cmdSlice == slice
      let targetHit := cached?.isSome
      let found? ← match cached? with
        | some t => pure (some t)
        | none => elaborateTarget ictx fullText relPath prevId pstate cstate (prev?.any (·.staleProofs)) nextId
      let some target := found?
        | let hint := match cps.back? with
            | some lastCp =>
              let lastStart := (ictx.fileMap.toPosition ⟨lastCp.startByte⟩).line
              s!" (last command spans lines {lastStart}-{lastCp.endLine})"
            | none => ""
          writeResponse respPath (Json.mkObj [
            ("ok", Json.bool false), ("status", Json.str "error"),
            ("error", Json.str s!"No command found at line {lineNo}{hint}")])
          reply (Json.mkObj [("forked", Json.bool false), ("done", Json.bool true)])
          continue
      target? := some target
      let colNo? := (reqJson.getObjValAs? Nat "col").toOption
      let cpid ← leanboostFork
      if cpid == 0 then
        if op == "goals" then
          runGoalsChild target lineNo colNo? respPath
        else
          runTryChild target lineNo colNo? (str "tactic") respPath
      reply (Json.mkObj ([("forked", Json.bool true), ("pid", toJson cpid.toNat),
        ("target_cached", Json.bool targetHit)] ++ counts))
    | "lookup", _ =>
      let pstateStart := (cps.back?.map (·.parserAfter)).getD hdrParser
      let cstateStart := (cps.back?.map (·.stateAfter)).getD fileBase
      let cpid ← leanboostFork
      if cpid == 0 then
        runLookupInFileChild ictx pstateStart cstateStart (str "src") respPath
      reply (Json.mkObj ([("forked", Json.bool true), ("pid", toJson cpid.toNat)] ++ counts))
    | _, _ =>
      reply (Json.mkObj [("forked", Json.bool false), ("error", Json.str s!"bad request op={op}")])
