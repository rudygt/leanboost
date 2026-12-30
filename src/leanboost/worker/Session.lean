import Lean
import Lean.Elab.Frontend
import AlgebraKey
import AlgebraApply
import ProofSnapshot
import NormScan

open Lean Elab

@[extern "leanboost_fork"] opaque leanboostFork : IO UInt32
@[extern "leanboost_waitpid"] opaque leanboostWaitpid (pid : UInt32) : IO UInt32
@[extern "leanboost_waitpid_timeout"] opaque leanboostWaitpidTimeout (pid : UInt32) (timeoutMs : UInt32) : IO UInt32
@[extern "leanboost_try_waitpid"] opaque leanboostTryWaitpid (pid : UInt32) : IO UInt32
@[extern "leanboost_kill_pid"] opaque leanboostKillPid (pid : UInt32) : IO Unit
@[extern "leanboost_set_pdeathsig"] opaque leanboostSetPdeathsig : IO Unit
@[extern "leanboost_setpgid_self"] opaque leanboostSetpgidSelf : IO Unit
@[extern "leanboost_reap_any"] opaque leanboostReapAny : IO Unit
@[extern "leanboost_exit"] opaque leanboostExitNow (code : UInt32) : IO Unit
@[extern "leanboost_reset_task_manager"] opaque leanboostResetTaskManager : IO Unit
@[extern "leanboost_seal_heap"] opaque leanboostSealHeap : IO Bool
@[extern "leanboost_mark_deep"] opaque leanboostMarkDeep (env : @& Environment) : IO UInt64
@[extern "leanboost_mark_deep"] opaque leanboostMarkDeepAll (envs : @& Array Environment) : IO UInt64

/-- Whether requests run in this process instead of a fork of it (`LEANBOOST_NO_FORK=1`, the default on macOS).
There, `fork()` of a process that has imported Mathlib takes a second or more: Lean maps each `.olean` file at
its own fixed address, and the kernel's cost grows with how widely those mappings are spread. -/
def noForkMode : IO Bool := return (← IO.getEnv "LEANBOOST_NO_FORK") == some "1"

/-- In no-fork mode, the cancel token of the request that is running: set at its deadline. Commands and tactics
it elaborates check it (`Core.checkInterrupted`, in every `whnf`, `isDefEq` and `simp` step) and stop. -/
initialize requestCancelRef : IO.Ref (Option IO.CancelToken) ← IO.mkRef none
@[extern "leanboost_stdin_ready"] opaque leanboostStdinReady : IO Bool
@[extern "leanboost_fd_ready"] opaque leanboostFdReady (fd : UInt32) : IO Bool
@[extern "leanboost_vsock_listen"] opaque leanboostVsockListen (port : UInt32) : IO UInt32
@[extern "leanboost_unix_listen"] opaque leanboostUnixListen (path : @& String) : IO UInt32
@[extern "leanboost_sock_accept"] opaque leanboostSockAccept (listenFd : UInt32) : IO UInt32
@[extern "leanboost_fd_read_msg"] opaque leanboostFdReadMsg (fd : UInt32) : IO String
@[extern "leanboost_fd_write_msg"] opaque leanboostFdWriteMsg (fd : UInt32) (s : @& String) : IO Unit
@[extern "leanboost_fd_close"] opaque leanboostFdClose (fd : UInt32) : IO Unit
@[extern "leanboost_recv_bundle"] opaque leanboostRecvBundle (fd : UInt32) (count : UInt32) (destDir : @& String) : IO UInt64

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

/-- A tactic step or `rw` rule, with the keys of its goals before and after. Lines count from the command's first. -/
structure StepRecord where
  span   : Array Nat
  kind   : String
  before : Json
  after  : Json

/-- The steps of a command, and the lists they are in: every tactic block and `rw` list, with its items' spans. -/
structure CmdSteps where
  steps  : Array StepRecord := #[]
  lists  : Array (String × Array (Array Nat)) := #[]
  failed : Nat := 0
  nanos  : Nat := 0

/-- An `example`, which leaves no declaration behind: its statement as written, and whether it uses `sorry`. -/
structure ExampleInfo where
  statement : String
  hasSorry  : Bool

def ExampleInfo.encodeJson (e : ExampleInfo) : Json :=
  Json.mkObj [("statement", Json.str e.statement), ("sorry", Json.bool e.hasSorry)]

structure CmdCheckpoint where
  /-- Unique per elaborated state; a spliced (shifted) checkpoint keeps the id of the state it carries. -/
  id          : Nat
  startByte   : Nat
  endByte     : Nat
  endLine     : Nat
  cmdStartLine : Nat
  cmdEndLine   : Nat
  elabMs       : Float
  heartbeats   : Nat
  tactics      : Nat
  tokens       : Nat
  decls        : Array String
  /-- The attributes the command applies, as `commandAttrs` spells them. -/
  attrs        : Array String
  preview      : String
  cmdSlice    : String
  parserAfter : Parser.ModuleParserState
  stateAfter  : Command.State
  diags       : Array DiagEntry
  isTerminal  : Bool
  /-- For a `theorem`/`lemma`/`example`: the command text before its body. -/
  proofHeader? : Option String
  example?     : Option ExampleInfo
  /-- The command cannot observe the proof of an earlier theorem (`blindToProofs`). -/
  blindToProofs : Bool
  /-- `stateAfter.env` may hold an outdated proof of an earlier theorem: the checkpoint was spliced after
  a proof edit, or elaborated on such a state. Only commands with `blindToProofs` may run on it. -/
  staleProofs : Bool
  /-- Spliced after a proof edit that changed the internal constants its command declares (an `omega`
  `_proof_1`, an auxiliary lemma, a `native_decide` axiom). A later proof elaborated afresh can pick those up
  through the auxiliary-lemma cache, so `stateAfter.env` may differ from a fresh elaboration by more than
  outdated proofs. Checks may still run on it; `interface` does not, since the axioms it reads could be wrong. -/
  staleAxioms : Bool := false
  /-- The command's tactic steps, if it was elaborated since the first `steps` request. -/
  steps? : Option CmdSteps := none

/-- The text a file had when its checkpoints were taken, and the checkpoints. -/
structure FileCache where
  text : String
  cps  : Array CmdCheckpoint
  /-- The most recent saved version seen by this worker. Overlay requests keep its slot. -/
  saved : Bool := false

structure HeaderSpec where
  isModule : Bool
  imports  : Array Import
  deriving BEq

def makeHeaderSpec (hdr : HeaderSyntax) : HeaderSpec :=
  { isModule := hdr.isModule, imports := hdr.imports }

def sliceBytes (s : String) (b0 b1 : Nat) : String :=
  let start : String.Pos.Raw := ⟨b0⟩
  let stop : String.Pos.Raw := ⟨b1⟩
  if b0 < b1 && String.Pos.Raw.isValid s start && String.Pos.Raw.isValid s stop then
    String.Pos.Raw.extract s start stop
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
  elabMs      : Float
  heartbeats  : Nat

/-- A command parsed ahead of its elaboration, with what parsing it cost: `stepOneCommand` adds that cost
to the command's time and heartbeats, so a command reports the same totals however it was parsed. -/
structure ParsedCommand where
  stx         : Syntax
  parserAfter : Parser.ModuleParserState
  msgs        : MessageLog
  nanos       : Nat
  heartbeats  : Nat

def parseNextCommand (ictx : Parser.InputContext) (pstate : Parser.ModuleParserState)
    (cmdState : Command.State) : IO ParsedCommand := do
  let t0 ← IO.monoNanosNow
  let hb0 ← IO.getNumHeartbeats
  let (stx, parserAfter, msgs) := peekNextCommand ictx pstate cmdState
  let hb1 ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  return { stx, parserAfter, msgs, nanos := t1 - t0, heartbeats := hb1 - hb0 }

/-- `Frontend.elabCommandAtFrontend`, whose command context has no cancel token, with `tk` as that token. -/
def elabCommandCancellable (stx : Syntax) (tk : IO.CancelToken) : Frontend.FrontendM Unit := do
  let ctx ← read
  let s ← get
  let cmdCtx : Command.Context := {
    cmdPos := s.cmdPos, fileName := ctx.inputCtx.fileName, fileMap := ctx.inputCtx.fileMap
    snap? := none, cancelTk? := some tk }
  -- Bound first: Lean 4.33 and 4.34 give `elabCommandTopLevel` an optional `cmds` argument.
  let act : Command.CommandElabM Unit := Command.elabCommandTopLevel stx
  match (← liftM <| EIO.toIO' <| (act cmdCtx).run s.commandState) with
  | .error e => throw <| IO.Error.userError s!"unexpected internal error: {← e.toMessageData.toString}"
  | .ok (_, sNew) => Frontend.setCommandState sNew

/-- The messages of a command's snapshot tasks, which Lean's frontend reports with the command's own: a
declaration realized on first use (an equation lemma that `simp [f]` asks for) logs there, including the
"declaration uses `sorry`" of one built from a definition that failed. -/
partial def snapshotTreeMessages (t : Language.SnapshotTree) : IO MessageLog := do
  let mut log := t.element.diagnostics.msgLog
  for c in t.children do
    log := log ++ (← snapshotTreeMessages (← IO.wait c.task))
  return log

/-- Lean 4.36's `runModuleLintersAsync`, which `lean` runs on the end-of-file command: module linters such as
Mathlib's `missingEnd` and `privateModule` run there. Looked up by name because older versions lack it. -/
unsafe def moduleLintersRunnerImpl (env : Environment) (opts : Options) :
    Option (Array Syntax → Command.CommandElabM Unit) :=
  (env.evalConst (Array Syntax → Command.CommandElabM Unit) opts `Lean.Elab.Command.runModuleLintersAsync).toOption

@[implemented_by moduleLintersRunnerImpl]
opaque moduleLintersRunner (env : Environment) (opts : Options) : Option (Array Syntax → Command.CommandElabM Unit)

/-- Run the module linters after the end-of-file command, as `lean` does. They get no commands: of the
linters that exist, only `#min_imports` reads them. -/
def runModuleLinters (ictx : Parser.InputContext) (cmdPos : String.Pos.Raw) (st : Command.State) :
    IO Command.State := do
  let some run := moduleLintersRunner st.env st.scopes.head!.opts | return st
  let cmdCtx : Command.Context := {
    cmdPos, fileName := ictx.fileName, fileMap := ictx.fileMap, snap? := none, cancelTk? := none }
  let act : Command.CommandElabM Unit := try run #[] catch ex => logException ex
  match (← EIO.toIO' <| (act cmdCtx).run st) with
  | .ok (_, st') => return st'
  | .error _ => return st

/-- Elaborate exactly one command starting from `(pstate, cmdState)`. Linters such as
`unusedVariables` read the command's info trees, so a check that should match `lean` enables them;
the trees are dropped with the command state's `infoState` afterwards.

The command is parsed here, not by `Frontend.processCommand`: `elabCommandTopLevel` starts by emptying
the message log, which would drop the parse errors that `lean` reports. -/
def stepOneCommand
    (ictx : Parser.InputContext)
    (pstate : Parser.ModuleParserState)
    (cmdState : Command.State)
    (enableInfo : Bool := false)
    (parsed? : Option ParsedCommand := none) : IO StepResult := do
  let parsed ← match parsed? with
    | some parsed => pure parsed
    | none => parseNextCommand ictx pstate cmdState
  let { stx, parserAfter, msgs := parseMsgs, .. } := parsed
  let t0 ← IO.monoNanosNow
  let hb0 ← IO.getNumHeartbeats
  let initState := { cmdState with
    messages := {}
    infoState := { enabled := enableInfo }
    traceState := {}
    snapshotTasks := #[] }
  let fctx : Frontend.Context := { inputCtx := ictx }
  let fst : Frontend.State := {
    commandState := initState
    parserState := parserAfter
    cmdPos := pstate.pos
    commands := #[stx]
  }
  -- What the command prints (a tactic's `dbg_trace`, say) is one more message at its start, as in `lean`
  -- (`doElab` in `Lean.Language.Lean`), and never reaches the worker's own streams.
  let (output, stElab) ← IO.FS.withIsolatedStreams
      (isolateStderr := Core.stderrAsMessages.get cmdState.scopes.head!.opts) do
    let (_, fst') ← match ← requestCancelRef.get with
      | none => ((Frontend.elabCommandAtFrontend stx).run fctx).run fst
      | some tk => ((elabCommandCancellable stx tk).run fctx).run fst
    if Parser.isTerminalCommand stx then
      runModuleLinters ictx pstate.pos fst'.commandState
    else
      pure fst'.commandState
  let mut stAfter := stElab
  if !output.isEmpty then
    stAfter := { stAfter with messages := stAfter.messages.add {
      fileName := ictx.fileName, severity := .information
      pos := ictx.fileMap.toPosition pstate.pos, data := output } }
  let mut snapMsgs : MessageLog := {}
  for t in stAfter.snapshotTasks do
    snapMsgs := snapMsgs ++ (← snapshotTreeMessages (← IO.wait t.task))
  stAfter := { stAfter with snapshotTasks := #[] }
  let hb1 ← IO.getNumHeartbeats
  let t1 ← IO.monoNanosNow
  let mut diags : Array DiagEntry := #[]
  for m in (parseMsgs ++ stAfter.messages ++ snapMsgs).toList do
    diags := diags.push (← messageToDiag m)
  return {
    isTerm := Parser.isTerminalCommand stx, stx, parserAfter
    stateAfter := stAfter, diags, trees := stAfter.infoState.trees.toList
    elabMs := (t1 - t0 + parsed.nanos).toFloat / 1000000.0
    heartbeats := hb1 - hb0 + parsed.heartbeats }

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
file's structure, and syntax extensions. Mathlib's `notation3` is one: it elaborates its expansion as a
term and defines a delaborator, which sees no more of a proof than a declaration does. -/
def proofBlindKinds : Array SyntaxNodeKind := #[
  ``Lean.Parser.Command.declaration, ``Lean.Parser.Command.«section», ``Lean.Parser.Command.«namespace»,
  ``Lean.Parser.Command.«end», ``Lean.Parser.Command.«open», ``Lean.Parser.Command.«variable»,
  ``Lean.Parser.Command.«universe», ``Lean.Parser.Command.«omit», ``Lean.Parser.Command.«include»,
  ``Lean.Parser.Command.«export», ``Lean.Parser.Command.«set_option»,
  ``Lean.Parser.Command.moduleDoc, ``Lean.Parser.Command.«mutual», ``Lean.Parser.Command.«attribute»,
  ``Lean.Parser.Command.«notation», ``Lean.Parser.Command.«mixfix», ``Lean.Parser.Command.«syntax»,
  ``Lean.Parser.Command.syntaxAbbrev, ``Lean.Parser.Command.syntaxCat, ``Lean.Parser.Command.«macro»,
  ``Lean.Parser.Command.«macro_rules», ``Lean.Parser.Command.«elab», ``Lean.Parser.Command.«elab_rules»,
  ``Lean.Parser.Command.grindPattern, ``Lean.Parser.Command.eoi, `Mathlib.Notation3.notation3]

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

/-- The constants `after` adds to `before` whose names satisfy `keep`. -/
def newConstants (before after : Environment) (keep : Name → Bool) : Array (Name × ConstantInfo) :=
  let push (out : Array (Name × ConstantInfo)) (n : Name) (ci : ConstantInfo) :=
    if !before.contains n && keep n then out.push (n, ci) else out
  let next := after.toKernelEnv.constants.map₂
  -- Newer Lean versions skip unchanged branches of the persistent constant map.
  let added : Array (Name × ConstantInfo) := by
    first
    | exact Lean.PersistentHashMap.foldlNewEntries push next before.toKernelEnv.constants.map₂ #[]
    | exact next.foldl push #[]
  added.reverse

/-- The constants `after` adds over `before` that a later command can refer to. Aux lemmas
(`foo._proof_1_1` from `grind`, `omega`, `decide +kernel`), matchers (`foo.match_1`) and equation
lemmas are left out: they are named after their parent declaration or derived again on demand, and
whether a proof makes them changes with every proof edit. -/
def addedConstants (before after : Environment) : Array (Name × ConstantInfo) :=
  newConstants before after fun n => !((privateToUserName? n).getD n).isInternalDetail && !isReservedName after n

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

def previewLine (slice : String) : String := Id.run do
  for line in slice.splitOn "\n" do
    let s := line.trimAscii.toString
    if !s.isEmpty && !s.startsWith "--" then
      return String.ofList (s.toList.take 80)
  return ""

def declNamesAdded (before after : Environment) : Array String :=
  (addedConstants before after).map fun (n, _) => ((privateToUserName? n).getD n).toString

def CmdCheckpoint.shift (cp : CmdCheckpoint) (dByte dLine : Int) : CmdCheckpoint :=
  { cp with
    startByte := (cp.startByte + dByte).toNat
    endByte := (cp.endByte + dByte).toNat
    endLine := (cp.endLine + dLine).toNat
    cmdStartLine := (cp.cmdStartLine + dLine).toNat
    cmdEndLine := (cp.cmdEndLine + dLine).toNat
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
command's header is unchanged, and it declares the same constants with the same statements. For a full
check every later cached command must be blind to proofs. A goal or tactic query can reuse a prefix of
that suffix if it already covers the target line. Reused checkpoints are shifted and marked as holding
`staleProofs` so a later command that observes proofs can still get a fresh environment, and as
`staleAxioms` when the edit changed the command's internal constants. With `sameInternals` that case does
not splice. -/
def spliceAfterProofEdit (old : FileCache) (k : Nat) (fullText : String) (before : Environment)
    (fresh : CmdCheckpoint) (stopBeforeLine? : Option Nat) (sameInternals : Bool := false) :
    Option (Array CmdCheckpoint) := do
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
  let internalsKept :=
    sameInterface (newConstants before fresh.stateAfter.env fun _ => true)
      (newConstants before oldCp.stateAfter.env fun _ => true)
  guard (internalsKept || !sameInternals)
  let dLine : Int := countNewlines fresh.cmdSlice - countNewlines oldCp.cmdSlice
  let rest := old.cps.extract (k + 1) old.cps.size
  let stop := (rest.findIdx? (!·.blindToProofs)).getD rest.size
  let reusable := rest.extract 0 stop
  if stop < rest.size then
    let targetLine ← stopBeforeLine?
    let last ← reusable.back?
    guard ((last.endLine + dLine).toNat > targetLine)
  return reusable.map fun cp =>
    { cp.shift dByte dLine with staleProofs := true, staleAxioms := cp.staleAxioms || !internalsKept }

/-- The command holding a `goals`/`try` target, elaborated in the parent with info trees. Requests
at any line of the same unchanged command, from the same checkpoint, reuse it. -/
structure TargetElab where
  cacheKey  : String
  prevId    : Nat
  startByte : Nat
  cmdSlice  : String
  envBefore : Environment
  envAfter  : Environment
  trees     : List InfoTree
  diags     : Array DiagEntry
  startLine : Nat
  endLine   : Nat

partial def countSyntaxTokens : Syntax → Nat
  | .missing => 0
  | .atom _ val => if val.trimAscii.isEmpty then 0 else 1
  | .ident .. => 1
  | .node _ _ args => args.foldl (fun acc a => acc + countSyntaxTokens a) 0

def countTacticSteps (trees : List InfoTree) : Nat := Id.run do
  let mut seen : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  for t in trees do
    for (i, ctx) in tacticNodes t do
      let (p0, p1) := tacticRange i ctx
      seen := seen.insert (p0.line, p0.column, p1.line, p1.column)
  return seen.size

def collapseWhitespace (s : String) : String := Id.run do
  let mut out := ""
  let mut gap := false
  for c in s.toList do
    if c.isWhitespace then
      gap := true
    else
      if gap && !out.isEmpty then
        out := out.push ' '
      gap := false
      out := out.push c
  return out

/-- The attributes a command applies, as written: each `@[...]` instance among the modifiers of a declaration
it declares (`theorem`, or a command that reuses its modifiers, such as Mathlib's `lemma`), and each
`attribute [...] ids` command whole, since that names its targets. -/
partial def commandAttrs (src : String) (stx : Syntax) : Array String :=
  go stx #[]
where
  text (s : Syntax) : String :=
    match s.getPos?, s.getTailPos? with
    | some p, some q => collapseWhitespace (sliceBytes src p.byteIdx q.byteIdx)
    | _, _ => ""
  instances (s : Syntax) (acc : Array String) : Array String :=
    if s.isOfKind ``Lean.Parser.Term.attrInstance then acc.push (text s)
    else s.getArgs.foldl (fun a c => instances c a) acc
  go (s : Syntax) (acc : Array String) : Array String :=
    if s.isOfKind ``Lean.Parser.Command.attribute then acc.push (text s)
    else if s.isOfKind ``Lean.Parser.Command.declModifiers then instances s acc
    else s.getArgs.foldl (fun a c => go c a) acc

/-- What an interface snapshot keeps of an `example`. `sorry` is found in the command's warnings, and in its
source in case `set_option warn.sorry false` hides them. -/
partial def exampleInfo? (src : String) (stx : Syntax) (diags : Array DiagEntry) : Option ExampleInfo := do
  guard (isExample stx)
  let statement ← proofHeaderOf src stx
  let written := (stx.find? fun s => s.isOfKind ``Lean.Parser.Term.sorry ||
    s.isOfKind ``Lean.Parser.Tactic.tacticSorry || s.isOfKind ``Lean.Parser.Tactic.tacticAdmit).isSome
  let warned := diags.any fun d => d.severity == "warning" && d.message.startsWith "declaration uses" &&
    (d.message.splitOn "sorry").length > 1
  return { statement := collapseWhitespace statement, hasSorry := written || warned }
where
  isExample (s : Syntax) : Bool :=
    if s.isOfKind ``Lean.Parser.Command.in then isExample s[2] else s[1].isOfKind ``Lean.Parser.Command.example

/-! ## Tactic steps with algebra keys (`AlgebraKey`) -/

/-- Whether to keep the steps of each command elaborated from now on: since the first `steps` request. -/
initialize recordSteps : IO.Ref Bool ← IO.mkRef false

partial def listItems (fm : FileMap) (line0 : Nat) (stx : Syntax) (out : Array (String × Array (Array Nat)) := #[]) :
    Array (String × Array (Array Nat)) := Id.run do
  let mut out := out
  let items? : Option (String × Array Syntax) :=
    if stx.isOfKind ``Lean.Parser.Tactic.tacticSeq1Indented then some ("tactics", stx[0].getSepArgs)
    else if stx.isOfKind ``Lean.Parser.Tactic.tacticSeqBracketed then some ("tactics", stx[1].getSepArgs)
    else if stx.isOfKind ``Lean.Parser.Tactic.rwRuleSeq then some ("rules", stx[1].getSepArgs)
    else none
  if let some (kind, items) := items? then
    out := out.push (kind, items.filterMap fun i => match i.getPos?, i.getTailPos? with
      | some a, some b =>
        let (a, b) := (fm.toPosition a, fm.toPosition b)
        some #[a.line - line0, a.column, b.line - line0, b.column]
      | _, _ => none)
  for a in stx.getArgs do
    out := listItems fm line0 a out
  return out

/-- `tacticNodes`, and the rules of a `rw`: Lean records each as a node of the rule and the comma after it. -/
partial def stepNodes (tree : InfoTree) (ctx? : Option ContextInfo := none) : List (TacticInfo × ContextInfo) :=
  match tree with
  | .context ctx t => stepNodes t (ctx.mergeIntoOuter? ctx?)
  | .node info children =>
    let rest := children.toList.flatMap (stepNodes · ctx?)
    match info, ctx? with
    | .ofTacticInfo i, some ctx =>
      if isTacticStep i.stx then (i, ctx) :: rest
      else if i.stx.isOfKind nullKind && i.stx[0].isOfKind ``Lean.Parser.Tactic.rwRule then
        ({ i with stx := i.stx[0] }, ctx) :: rest
      else rest
    | _, _ => rest
  | .hole _ => []

def goalKeysJson (ctx : ContextInfo) (mctx : MetavarContext) (goals : List MVarId)
    (cache : IO.Ref AlgebraKey.State) : IO Json := do
  let (keys, st) ← { ctx with mctx }.runMetaM {} <| (goals.mapM AlgebraKey.goalKey).run (← cache.get)
  cache.set st
  return Json.arr <| keys.toArray.map fun k => Json.mkObj <| [
    ("target", Json.str (toString k.target)), ("hyps", Json.str (toString k.hyps)), ("prop", Json.bool k.prop),
    ("identity", Json.bool k.identity)] ++ (if k.combos.isEmpty then [] else [("combos", toJson k.combos)]) ++
    match k.hyp? with
      | some h => [("hyp", Json.str h.toString)]
      | none => []

def firstLine (ictx : Parser.InputContext) (pstate : Parser.ModuleParserState) (stx : Syntax) : Nat :=
  (ictx.fileMap.toPosition (stx.getPos?.getD pstate.pos)).line

def stepsOf (ictx : Parser.InputContext) (line0 : Nat) (stx : Syntax) (trees : List InfoTree) : IO CmdSteps := do
  let t0 ← IO.monoNanosNow
  let cache ← IO.mkRef ({} : AlgebraKey.State)
  let mut steps := #[]
  let mut failed := 0
  for t in trees do
    for (i, ctx) in stepNodes t do
      if i.goalsBefore.isEmpty then continue
      let (a, b) := tacticRange i ctx
      try
        steps := steps.push {
          span := #[a.line - line0, a.column, b.line - line0, b.column], kind := i.stx.getKind.toString
          before := ← goalKeysJson ctx i.mctxBefore i.goalsBefore cache
          after := ← goalKeysJson ctx i.mctxAfter i.goalsAfter cache }
      catch _ => failed := failed + 1
  return { steps, failed, lists := listItems ictx.fileMap line0 stx, nanos := (← IO.monoNanosNow) - t0 }

/-- Elaborate the command at `pstate` into a checkpoint with a fresh id; also returns its info trees.
`staleProofs` is that of the checkpoint `cstate` comes from, which the new one inherits. -/
def elabCheckpoint (ictx : Parser.InputContext) (fullText : String) (pstate : Parser.ModuleParserState)
    (cstate : Command.State) (staleProofs : Bool) (nextId : IO.Ref Nat)
    (parsed? : Option ParsedCommand := none) : IO (CmdCheckpoint × List InfoTree) := do
  let startB := pstate.pos.byteIdx
  let step ← stepOneCommand ictx pstate cstate (enableInfo := true) (parsed? := parsed?)
  let endB := step.parserAfter.pos.byteIdx
  let slice := sliceBytes fullText startB endB
  let id ← nextId.modifyGet fun n => (n, n + 1)
  let cp : CmdCheckpoint := {
    id, startByte := startB, endByte := endB
    endLine := (ictx.fileMap.toPosition step.parserAfter.pos).line
    cmdStartLine := (ictx.fileMap.toPosition (step.stx.getPos?.getD pstate.pos)).line
    cmdEndLine := (ictx.fileMap.toPosition (step.stx.getTailPos?.getD step.parserAfter.pos)).line
    elabMs := step.elabMs
    heartbeats := step.heartbeats
    tactics := countTacticSteps step.trees
    tokens := countSyntaxTokens step.stx
    decls := declNamesAdded cstate.env step.stateAfter.env
    attrs := commandAttrs fullText step.stx
    preview := previewLine slice
    cmdSlice := slice
    parserAfter := step.parserAfter
    stateAfter := cleanStateForCache step.stateAfter
    diags := step.diags
    isTerminal := step.isTerm
    proofHeader? := proofHeaderOf fullText step.stx
    example? := exampleInfo? fullText step.stx step.diags
    blindToProofs := blindToProofs step.stx
    steps? := ← if ← recordSteps.get then
        some <$> stepsOf ictx (firstLine ictx pstate step.stx) step.stx step.trees
      else pure none
    staleProofs }
  return (cp, step.trees)

def TargetElab.ofCheckpoint (ictx : Parser.InputContext) (cacheKey : String) (prevId : Nat)
    (envBefore : Environment) (cp : CmdCheckpoint) (trees : List InfoTree) : TargetElab :=
  { cacheKey, prevId, startByte := cp.startByte, cmdSlice := cp.cmdSlice, envBefore, trees, diags := cp.diags
    envAfter := cp.stateAfter.env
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
    (fullText cacheKey : String)
    (hdrParser : Parser.ModuleParserState)
    (baseCmdState : Command.State)
    (versions : Array FileCache)
    (stopBeforeLine? : Option Nat)
    (allowSplice : Bool)
    (nextId : IO.Ref Nat) (sameInternals : Bool := false) : IO SyncResult := do
  let matched := versions.map fun v => (v,
    if fullText == v.text then v.cps.size else matchPrefix fullText hdrParser.pos.byteIdx v.cps)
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
    let parsed ← parseNextCommand ictx pstate cstate
    let { stx, parserAfter := pNext, msgs := parseMsgs, .. } := parsed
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
    let (cp, trees) ← elabCheckpoint ictx fullText pstate cstate stale nextId (some parsed)
    let hasErr := cp.diags.any (·.severity == "error")
    if target?.isNone || (hasErr && !targetHasErr) then
      target? := some (TargetElab.ofCheckpoint ictx cacheKey prevId cstate.env cp trees)
      targetHasErr := hasErr
    let first := added == 0
    cps := cps.push cp
    added := added + 1
    let mut last := cp
    if first && allowSplice then
      if let some rest := spliceFrom.findSome? (spliceAfterProofEdit · k fullText cstate.env cp stopBeforeLine? sameInternals) then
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
  cacheKey : String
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
  startLine   : Nat
  startCol    : Nat
  endLine     : Nat
  endCol      : Nat
  isSorry     : Bool

def collectCandidates (trees : List InfoTree) : Array TacticCandidate := Id.run do
  let mut out : Array TacticCandidate := #[]
  for t in trees do
    for (i, ctx) in tacticNodes t do
      let (p0, p1) := tacticRange i ctx
      out := out.push {
        info := i
        ctx := ctx
        startLine := p0.line
        startCol := p0.column
        endLine := p1.line
        endCol := p1.column
        isSorry := i.stx.isOfKind `Lean.Parser.Tactic.tacticSorry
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
    if c.startLine == line && !c.info.goalsBefore.isEmpty then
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

/-- A declaration a request names instead of a line. `leanboost/places.py` finds it in the file's text, with the
positions of its `sorry`s. -/
structure DeclPlace where
  name     : String
  lastLine : Nat
  sorries  : Array (Nat × Nat)
  /-- Which `sorry`, from 1; the first one with open goals if none is asked for. -/
  sorry?   : Option Nat

/-- Where a `goals` or `try` request points: at a line, or at a declaration, whose first line `line` is then. -/
structure Place where
  line  : Nat
  col?  : Option Nat
  decl? : Option DeclPlace

def Place.ofJson (req : Json) (line : Nat) : Place where
  line
  col? := (req.getObjValAs? Nat "col").toOption
  decl? := do
    let d ← (req.getObjVal? "decl").toOption
    return {
      name := ← (d.getObjValAs? String "name").toOption
      lastLine := ← (d.getObjValAs? Nat "last_line").toOption
      sorries := (d.getObjValAs? (Array (Nat × Nat)) "sorries").toOption.getD #[]
      sorry? := (d.getObjValAs? Nat "sorry").toOption }

/-- The tactic at `p`, and the fields that say which place of a named declaration it is: a `sorry`, else the first
error, else the first tactic. -/
def Place.locate (p : Place) (target : TargetElab) : Except String (TacticCandidate × List (String × Json)) := do
  let cands := collectCandidates target.trees
  let some d := p.decl?
    | match pickCandidate cands p.line p.col? with
      | some c => return (c, [])
      | none => throw s!"No tactic goal state at line {p.line} (command spans lines {target.startLine}-{target.endLine})"
  let inside (line : Nat) : Bool := p.line <= line && line <= d.lastLine
  let own := cands.filter fun c => inside c.startLine && !c.info.goalsBefore.isEmpty
  let result (c : TacticCandidate) (place : String) (more : List (String × Json) := []) :=
    (c, [("decl", Json.str d.name), ("place", Json.str place), ("sorries", toJson d.sorries)] ++ more)
  let sorryAt (pos : Nat × Nat) : Option TacticCandidate :=
    own.find? fun c => c.isSorry && c.startLine == pos.1 && c.startCol == pos.2
  let errors := target.diags.filter fun e => e.severity == "error" && inside e.line
    && !e.message.startsWith "declaration uses"
  let noGoals (pos : Nat × Nat) : String :=
    s!"No tactic goal state at the `sorry` at {pos.1}:{pos.2} of `{d.name}`: " ++
      match errors.find? fun e => e.line < pos.1 || (e.line == pos.1 && e.col < pos.2) with
      | some e => s!"the error at {e.line}:{e.col} may keep Lean from reaching it"
      | none => "it stands for a term; write `by sorry` to see its goal"
  if let some n := d.sorry? then
    let pos := d.sorries.getD (n - 1) (0, 0)
    match sorryAt pos with
    | some c => return result c "sorry" [("sorry", toJson n)]
    | none => throw (noGoals pos)
  for h : i in [0:d.sorries.size] do
    if let some c := sorryAt d.sorries[i] then
      return result c "sorry" [("sorry", toJson (i + 1))]
  let unsolved (e : DiagEntry) : Bool := e.message.startsWith "unsolved goals"
  if let some e := errors.find? (!unsolved ·) then
    if let some c := pickCandidate own e.line (some e.col) then
      return result c "first error"
  if let some e := errors.find? unsolved then
    throw s!"No tactic goal state for the {e.message}\nat {e.line}:{e.col} of `{d.name}`: write `sorry` where the missing step belongs"
  if let some pos := d.sorries[0]? then
    throw (noGoals pos)
  let before (a b : TacticCandidate) : Bool :=
    a.startLine < b.startLine || (a.startLine == b.startLine && a.startCol < b.startCol)
  let first? := own.foldl (init := none) fun best? c =>
    if best?.all (before c ·) then some c else best?
  match first? with
  | some c => return result c "first tactic"
  | none => throw s!"No tactic goal state in `{d.name}`: its proof has no tactics"

def formatGoalsBefore (c : TacticCandidate) : IO (Array String) := do
  let fmts ← ppGoalsAt c.ctx c.info.mctxBefore c.info.goalsBefore
  return fmts.toArray.map (fun f => (toString f).trimAscii.toString)

def formatGoalsAfter (c : TacticCandidate) : IO (Array String) := do
  let fmts ← ppGoalsAt c.ctx c.info.mctxAfter c.info.goalsAfter
  return fmts.toArray.map (fun f => (toString f).trimAscii.toString)

/-- `e` as a function of the variables it mentions and of those in their types, each bound once. -/
private def abstractAllLambdaFVars (e : Expr) : MetaM Expr := do
  let used ← (Lean.collectFVars {} e).addDependencies
  let fvars ← (← Meta.sortFVarIds used.fvarIds).filterM fun id => do
    let d ← id.getDecl
    -- A declaration that is still being defined, as a recursive call names it, is a hypothesis to the kernel check.
    return !d.isImplementationDetail || d.isAuxDecl
  Meta.mkLambdaFVars (fvars.map .fvar) e

/-- Kernel-verify `snap.rootGoals` via `addDecl` when closing a single root goal. -/
def checkRootGoalKernel (snap : ProofSnapshot) : IO String := do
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
def verifyClosedSubgoals (snap : ProofSnapshot) (targetGoals : List MVarId) : IO (Bool × String) := do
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

/-- The declarations that the proofs of `goals` use while they are still being defined: the theorem itself in a
recursive call, or a `where` or `let rec` lemma. -/
def declsInProgress (snap : ProofSnapshot) (goals : List MVarId) : IO (Array Name) := do
  let (res, _) ← snap.runMetaM do
    let mut out : Array Name := #[]
    for g in goals do
      out ← g.withContext do
        let used := (Lean.collectFVars {} (← instantiateMVars (mkMVar g))).fvarSet
        return (← getLCtx).foldl (init := out) fun out d =>
          if d.isAuxDecl && used.contains d.fvarId && !out.contains d.userName then out.push d.userName else out
    return out
  return res

/-! ## Child Execution Routines -/

def writeResponse (respPath : System.FilePath) (out : Json) : IO Unit := do
  -- Append `.tmp` rather than `withExtension "tmp"` so `foo.sub.0` and `foo.sub.1` never collide.
  let tmp := System.FilePath.mk s!"{respPath}.tmp"
  IO.FS.writeFile tmp (toString out ++ "\n")
  IO.FS.rename tmp respPath

structure CmdProfile where
  startLine  : Nat
  endLine    : Nat
  decls      : Array String
  preview    : String
  elabMs     : Float
  heartbeats : Nat
  tactics    : Nat
  tokens     : Nat
  hasErrors  : Bool
  cached     : Bool

def CmdProfile.encodeJson (p : CmdProfile) : Json :=
  let lines := if p.endLine >= p.startLine then p.endLine - p.startLine + 1 else 0
  Json.mkObj [
    ("start_line", toJson p.startLine),
    ("end_line", toJson p.endLine),
    ("lines", toJson lines),
    ("decls", Json.arr (p.decls.map Json.str)),
    ("preview", Json.str p.preview),
    ("elab_ms", toJson p.elabMs),
    ("heartbeats", toJson p.heartbeats),
    ("tactics", toJson p.tactics),
    ("tokens", toJson p.tokens),
    ("has_errors", Json.bool p.hasErrors),
    ("cached", Json.bool p.cached)
  ]

def CmdCheckpoint.toProfile (cp : CmdCheckpoint) (cached : Bool) : CmdProfile :=
  { startLine := cp.cmdStartLine
    endLine := cp.cmdEndLine
    decls := cp.decls
    preview := cp.preview
    elabMs := cp.elabMs
    heartbeats := cp.heartbeats
    tactics := cp.tactics
    tokens := cp.tokens
    hasErrors := cp.diags.any (·.severity == "error")
    cached }

def runProfileChild
    (ictx : Parser.InputContext)
    (fullText : String)
    (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State)
    (prefixDiags : Array DiagEntry)
    (prefixProfs : Array CmdProfile)
    (respPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut pstate := pstate0
  let mut cstate := cstate0
  let mut allDiags := prefixDiags
  let mut profs := prefixProfs
  let mut steps := 0
  while true do
    let startB := pstate.pos.byteIdx
    let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
    let endB := step.parserAfter.pos.byteIdx
    allDiags := allDiags ++ step.diags
    if !step.isTerm then
      let slice := sliceBytes fullText startB endB
      profs := profs.push {
        startLine := (ictx.fileMap.toPosition (step.stx.getPos?.getD pstate.pos)).line
        endLine := (ictx.fileMap.toPosition (step.stx.getTailPos?.getD step.parserAfter.pos)).line
        decls := declNamesAdded cstate.env step.stateAfter.env
        preview := previewLine slice
        elabMs := step.elabMs
        heartbeats := step.heartbeats
        tactics := countTacticSteps step.trees
        tokens := countSyntaxTokens step.stx
        hasErrors := step.diags.any (·.severity == "error")
        cached := false
      }
    pstate := step.parserAfter
    cstate := cleanStateForCache step.stateAfter
    steps := steps + 1
    if step.isTerm then
      break
  let t1 ← IO.monoNanosNow
  let hasErr := allDiags.any (fun d => d.severity == "error")
  let totalElabMs := profs.foldl (fun acc p => acc + p.elabMs) 0.0
  let totalHeartbeats := profs.foldl (fun acc p => acc + p.heartbeats) 0
  let totalTactics := profs.foldl (fun acc p => acc + p.tactics) 0
  let totalTokens := profs.foldl (fun acc p => acc + p.tokens) 0
  let totalLines := profs.foldl (fun acc p => acc + (if p.endLine >= p.startLine then p.endLine - p.startLine + 1 else 0)) 0
  writeResponse respPath <| Json.mkObj [
    ("ok", Json.bool (!hasErr)),
    ("has_errors", Json.bool hasErr),
    ("total_elab_ms", toJson totalElabMs),
    ("total_heartbeats", toJson totalHeartbeats),
    ("total_tactics", toJson totalTactics),
    ("total_tokens", toJson totalTokens),
    ("total_lines", toJson totalLines),
    ("child_steps", toJson steps),
    ("child_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("commands", Json.arr (profs.map CmdProfile.encodeJson)),
    ("diagnostics", Json.arr (allDiags.map DiagEntry.encodeJson))
  ]

def constantKindName : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"
  | .quotInfo _ => "quot"

instance : MonadEnv (StateM Environment) where
  getEnv := get
  modifyEnv := modify

/-- How `declAxioms` lists a constant whose body is not loaded: its axioms are unknown, and it must not pass for
axiom-free. `resolveAxioms` replaces it by the axioms. -/
def unresolvedPrefix : String := "unresolved import "

-- `axiomNames n`: the axioms `n` depends on. Up to Lean 4.37 each module records the axioms of its declarations,
-- and `collectAxioms` reads them, so it also sees through the statement-only stubs that a `module` file imports
-- theorems as. Lean 4.38 records nothing and collects from the bodies that are loaded.
-- `importedAxioms env fileName consts`: the axioms of each of `consts`, whose bodies are not loaded, from
-- `lake collect-axioms`, which loads them in a process of its own (as `#print axioms` does). Lean 4.38 and later.
open Elab Command in
run_cmd do
  let axiomNames := mkIdent `axiomNames
  let importedAxioms := mkIdent `importedAxioms
  if (← getEnv).contains `Lean.collectAxiomsCore then
    elabCommand (← `(def $axiomNames:ident : Name → StateM Environment (Array String) := fun n => do
      let r ← collectAxiomsCore n
      return r.axioms.map toString ++ r.unresolved.map fun c => unresolvedPrefix ++ toString c))
    elabCommand (← `(def $importedAxioms:ident (env : Environment) (fileName : String) (consts : Array Name) :
        IO (Array (Array Name)) := do
      let req : CollectAxioms.Request :=
        { imports := env.header.imports, searchPath := (← searchPathRef.get).toArray, consts }
      let out ← IO.Process.output (input? := some ((toJson req).compress ++ "\n")) {
        cmd := ((← findSysroot) / "bin" / "lake").toString
        args := #["collect-axioms", fileName, "--no-build", "--no-cache"] }
      if out.exitCode != 0 then
        throw <| IO.userError s!"`lake collect-axioms` failed: {out.stderr}"
      IO.ofExcept (Json.parse out.stdout >>= fromJson?)))
  else
    elabCommand (← `(def $axiomNames:ident : Name → StateM Environment (Array String) := fun n => do
      return (← collectAxioms n).map toString))
    elabCommand (← `(def $importedAxioms:ident (_ : Environment) (_ : String) (_ : Array Name) :
        IO (Array (Array Name)) := return #[]))

def declAxioms (env : Environment) (n : Name) : Array String :=
  (Id.run ((axiomNames n).run' env)).qsort (· < ·)

/-- `decls` (`extractInterface`) with the axioms of the imported constants that `declAxioms` could not see into.
They stay listed as unresolved when Lake cannot tell, for example because an import is out of date. -/
def resolveAxioms (env : Environment) (fileName : String) (decls : Array Json) : IO (Array Json) := do
  let axiomsOf (d : Json) : Array String := (d.getObjValAs? (Array String) "axioms").toOption.getD #[]
  let mut consts : Array Name := #[]
  for d in decls do
    for a in axiomsOf d do
      if a.startsWith unresolvedPrefix then
        let c := ((a.splitOn unresolvedPrefix).getD 1 "").toName
        if env.contains c && !consts.contains c then
          consts := consts.push c
  if consts.isEmpty then
    return decls
  let found ← try importedAxioms env fileName consts catch ex => IO.eprintln s!"fidelity: {ex}"; pure #[]
  if found.size != consts.size then
    return decls
  let mut known : Std.HashMap String (Array String) := {}
  for c in consts, axs in found do
    known := known.insert (unresolvedPrefix ++ toString c) (axs.map toString)
  return decls.map fun d =>
    let all := (axiomsOf d).flatMap fun a => known.getD a #[a]
    let unique := all.foldl (init := #[]) fun acc a => if acc.contains a then acc else acc.push a
    d.setObjVal! "axioms" (toJson (unique.qsort (· < ·)))

/-- The state right after the command that declared `c`, given the state after each command of the file in
order: the first of `envs` holding `c`. A command only adds constants, so bisection finds it. -/
def declaringEnv? (envs : Array Environment) (c : Name) : Option Environment := Id.run do
  if !(envs.back?.any (·.contains c)) then
    return none
  let mut lo := 0
  let mut hi := envs.size - 1  -- `envs[hi]` holds `c`
  while lo < hi do
    let mid := (lo + hi) / 2
    if envs[mid]?.any (·.contains c) then hi := mid else lo := mid + 1
  return envs[hi]?

/-- `c` as the command that declared it left it (`declaringEnv?`).

After a proof-only edit, the states after the edited command are reused from before the edit
(`spliceAfterProofEdit`), so the final state may hold the edited theorem's earlier proof. A command's own
constants are current in the state it produced: a reused command is byte-identical and blind to proofs, so it
declares what it declared before. -/
def fileConstant? (envs : Array Environment) (c : Name) : Option ConstantInfo :=
  (declaringEnv? envs c).bind (·.toKernelEnv.find? c)

/-- The axioms `n` depends on, as `collectAxioms` finds them (every axiom reachable through types, values and
an inductive's constructors), with each constant of the file read by `fileConstant?`. An imported constant's
axioms are what its module recorded (`declAxioms`), kept in `imported` across calls. -/
def fileDeclAxioms (baseEnv : Environment) (envs : Array Environment) (imported : Std.HashMap Name (Array String))
    (n : Name) : Array String × Std.HashMap Name (Array String) := Id.run do
  let mut imported := imported
  let mut seen : Std.HashSet Name := {}
  let mut out : Std.HashSet String := {}
  let mut todo : Array Name := #[n]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then
      continue
    seen := seen.insert c
    if baseEnv.contains c then
      let axs := match imported.get? c with
        | some axs => axs
        | none => declAxioms baseEnv c
      imported := imported.insert c axs
      for a in axs do
        out := out.insert a
      continue
    match fileConstant? envs c with
    | some (.axiomInfo v) =>
      out := out.insert c.toString
      todo := todo ++ v.type.getUsedConstants
    | some (.defnInfo v) => todo := todo ++ v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.thmInfo v) => todo := todo ++ v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.opaqueInfo v) => todo := todo ++ v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.quotInfo _) => pure ()
    | some (.ctorInfo v) => todo := todo ++ v.type.getUsedConstants
    | some (.recInfo v) => todo := todo ++ v.type.getUsedConstants
    | some (.inductInfo v) => todo := todo ++ v.type.getUsedConstants ++ v.ctors.toArray
    | none => pure ()
  return (out.toArray.qsort (· < ·), imported)

/-- The file's declarations: their statements, the values of those that are not theorems, attributes and
axioms. `envs` holds the state after each command, in order, the last being the final one. -/
def extractInterface (baseEnv : Environment) (envs : Array Environment)
    (attrsOf : Std.HashMap String (Array String)) : Array Json := Id.run do
  let some finalEnv := envs.back? | return #[]
  let kenv := finalEnv.toKernelEnv
  let mut items : Array (String × Json) := #[]
  let mut imported : Std.HashMap Name (Array String) := {}
  for (n, ci) in kenv.constants.map₂.toList do
    if baseEnv.contains n || isReservedName finalEnv n then
      continue
    let visibility := NormScan.classifyDecl n
    if visibility == "aux" then
      continue
    let ci := (fileConstant? envs n).getD ci
    let rawH := toString ((NormScan.hashDeclType ci.levelParams ci.type).run {}).1
    let alphaTy := (NormScan.alphaExprGo ci.type).run {} |>.1
    let alphaH := toString ((NormScan.hashDeclType ci.levelParams alphaTy).run {}).1
    let normH := NormScan.computeNormKey ci.levelParams ci.type
    let valHashJson : Json :=
      if ci.isTheorem then Json.null
      else match ci.value? (allowOpaque := true) with
        | some v =>
          let vNorm := v.replace fun
            | .const c ls => if isPrivateName c then some (.const (privateToUserName c) ls) else none
            | _ => none
          let av := (NormScan.alphaExprGo vNorm).run {} |>.1
          Json.str (toString ((NormScan.hashExpr128 av).run {}).1)
        | none => Json.null
    let (axioms, imported') := fileDeclAxioms baseEnv envs imported n
    imported := imported'
    let nameStr := ((privateToUserName? n).getD n).toString
    let obj := Json.mkObj [
      ("name", Json.str nameStr),
      ("raw_name", Json.str n.toString),
      ("visibility", Json.str visibility),
      ("kind", Json.str (constantKindName ci)),
      ("level_params", Json.arr (ci.levelParams.toArray.map (Json.str ∘ Name.toString))),
      ("raw_type_hash", Json.str rawH),
      ("alpha_type_hash", Json.str alphaH),
      ("norm_type_hash", Json.str normH),
      ("value_hash", valHashJson),
      ("attrs", Json.arr (((attrsOf.getD nameStr #[]).qsort (· < ·)).map Json.str)),
      ("axioms", Json.arr (axioms.map Json.str)),
      -- What the environment records, however the source said it: `abbrev`, `instance`, `class`.
      ("reducibility", Json.str ((reprStr (getReducibilityStatusCore finalEnv n)).replace "Lean.ReducibilityStatus." "")),
      ("instance_priority",
        match (Meta.instanceExtension.getState finalEnv).instanceNames.find? n with
        | some e => toJson e.priority
        | none => Json.null),
      ("is_class", Json.bool (isClass finalEnv n))
    ]
    items := items.push (nameStr, obj)
  let sorted := items.qsort fun a b => a.1 < b.1
  return sorted.map (·.2)

def runInterfaceChild
    (ictx : Parser.InputContext)
    (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State)
    (baseEnv : Environment)
    (prefixAttrs : Array (Array String × Array String))
    (prefixEnvs : Array Environment)
    (prefixExamples : Array ExampleInfo)
    (prefixDiags : Array DiagEntry)
    (respPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut pstate := pstate0
  let mut cstate := cstate0
  let mut allDiags := prefixDiags
  let mut cmdAttrs := prefixAttrs
  let mut envs := prefixEnvs
  let mut examples := prefixExamples
  let mut steps := 0
  while true do
    let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
    cmdAttrs := cmdAttrs.push (declNamesAdded cstate.env step.stateAfter.env, commandAttrs ictx.input step.stx)
    if let some e := exampleInfo? ictx.input step.stx step.diags then
      examples := examples.push e
    allDiags := allDiags ++ step.diags
    pstate := step.parserAfter
    cstate := cleanStateForCache step.stateAfter
    envs := envs.push cstate.env
    steps := steps + 1
    if step.isTerm then
      break
  -- A command that declares nothing (an `attribute` command) applies its attributes at file level.
  let mut attrsOf : Std.HashMap String (Array String) := {}
  let mut attrCmds : Array String := #[]
  for (names, attrs) in cmdAttrs do
    if names.isEmpty then
      attrCmds := attrCmds ++ attrs
    else
      for n in names do
        attrsOf := attrsOf.insert n (attrsOf.getD n #[] ++ attrs)
  let decls ← resolveAxioms baseEnv ictx.fileName (extractInterface baseEnv envs attrsOf)
  let t1 ← IO.monoNanosNow
  let hasErr := allDiags.any (fun d => d.severity == "error")
  writeResponse respPath <| Json.mkObj [
    ("ok", Json.bool (!hasErr)),
    ("has_errors", Json.bool hasErr),
    ("child_steps", toJson steps),
    ("child_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("declarations", Json.arr decls),
    ("attribute_commands", Json.arr ((attrCmds.qsort (· < ·)).map Json.str)),
    ("examples", Json.arr (examples.map ExampleInfo.encodeJson)),
    ("diagnostics", Json.arr (allDiags.map DiagEntry.encodeJson))
  ]

/-- Cut `diags` where `lean` stops reporting: past `maxErrors` errors (`0`: no limit), the first error over
the limit is reported as the limit's message, at its position, and nothing after it (`reportMessages` in
`Lean.Language`). `opts` are the options the file starts with, before any `set_option` in it, as `lean`'s. -/
def capErrors (opts : Options) (diags : Array DiagEntry) : Array DiagEntry := Id.run do
  let limit := Language.maxErrors.get opts
  if limit == 0 then return diags
  let mut out : Array DiagEntry := #[]
  let mut numErrors := 0
  for d in diags do
    if d.severity == "error" then
      numErrors := numErrors + 1
      if numErrors > limit then
        return out.push { d with
          message := s!"maximum number of errors ({limit}; from option `maxErrors`) reached, exiting" }
    out := out.push d
  return out

def runCheckChild
    (ictx : Parser.InputContext)
    (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State)
    (prefixDiags : Array DiagEntry)
    (fileOpts : Options)
    (respPath : System.FilePath) : IO Unit := do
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
  allDiags := capErrors fileOpts allDiags
  let t1 ← IO.monoNanosNow
  let hasErr := allDiags.any (fun d => d.severity == "error")
  writeResponse respPath <| Json.mkObj [
    ("ok", Json.bool (!hasErr)),
    ("has_errors", Json.bool hasErr),
    ("child_steps", toJson steps),
    ("child_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("diagnostics", Json.arr (allDiags.map DiagEntry.encodeJson))
  ]

def runKiminaChild
    (ictx : Parser.InputContext)
    (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State)
    (prefixDiags : Array DiagEntry)
    (infotreeMode : String)
    (respPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let mut pstate := pstate0
  let mut cstate := cstate0
  let mut allDiags := prefixDiags
  let mut allTrees : List InfoTree := []
  while true do
    let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
    allDiags := allDiags ++ step.diags
    allTrees := allTrees ++ step.trees
    pstate := step.parserAfter
    cstate := cleanStateForCache step.stateAfter
    if step.isTerm then
      break
  let cands := collectCandidates allTrees
  let mut seenSorries : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  let mut sorries : Array Json := #[]
  let mut sIdx : Nat := 0
  for c in cands do
    if c.isSorry && !c.info.goalsBefore.isEmpty then
      let span := (c.startLine, c.startCol, c.endLine, c.endCol)
      if !seenSorries.contains span then
        seenSorries := seenSorries.insert span
        let gs ← formatGoalsBefore c
        let goalTxt := gs[0]?.getD ""
        sorries := sorries.push <| Json.mkObj [
          ("pos", Json.mkObj [("line", toJson c.startLine), ("column", toJson c.startCol)]),
          ("endPos", Json.mkObj [("line", toJson c.endLine), ("column", toJson c.endCol)]),
          ("goal", Json.str goalTxt),
          ("proofState", toJson sIdx)
        ]
        sIdx := sIdx + 1
  -- Also collect term-mode `sorry`s (`:= sorry`, `exact sorry`, etc.), matching Lean REPL's sorry reporting.
  for tree in allTrees do
    let termSorries := tree.deepestNodes fun ctx info _ =>
      match info with
      | .ofTermInfo ti =>
        if ti.expr.isSorry then some (ctx, ti) else none
      | _ => none
    for (ctx, ti) in termSorries do
      if let (some sp, some ep) := (ti.stx.getPos? true, ti.stx.getTailPos? true) then
        let sPos := ctx.fileMap.toPosition sp
        let ePos := ctx.fileMap.toPosition ep
        let span := (sPos.line, sPos.column, ePos.line, ePos.column)
        if !seenSorries.contains span then
          seenSorries := seenSorries.insert span
          let goalTxt ← try
            ctx.runMetaM ti.lctx do
              let ty ← Meta.inferType ti.expr >>= instantiateMVars
              let fmt ← Meta.ppExpr ty
              pure s!"⊢ {fmt}"
          catch _ => pure ""
          sorries := sorries.push <| Json.mkObj [
            ("pos", Json.mkObj [("line", toJson sPos.line), ("column", toJson sPos.column)]),
            ("endPos", Json.mkObj [("line", toJson ePos.line), ("column", toJson ePos.column)]),
            ("goal", Json.str goalTxt),
            ("proofState", toJson sIdx)
          ]
          sIdx := sIdx + 1
  let wantTactics := !infotreeMode.isEmpty && infotreeMode != "none"
  let mut seenTacs : Std.HashSet (Nat × Nat × Nat × Nat) := {}
  let mut tactics : Array Json := #[]
  if wantTactics then
    for c in cands do
      if !c.info.goalsBefore.isEmpty then
        let span := (c.startLine, c.startCol, c.endLine, c.endCol)
        if !seenTacs.contains span then
          seenTacs := seenTacs.insert span
          let gs ← formatGoalsBefore c
          let tacStr := Format.pretty (← ppTactic c.info c.ctx)
          tactics := tactics.push <| Json.mkObj [
            ("pos", Json.mkObj [("line", toJson c.startLine), ("column", toJson c.startCol)]),
            ("endPos", Json.mkObj [("line", toJson c.endLine), ("column", toJson c.endCol)]),
            ("goals", Json.str (String.intercalate "\n\n" gs.toList)),
            ("tactic", Json.str tacStr)
          ]
  let msgs := allDiags.map fun d =>
    let sev := if d.severity == "information" then "info" else d.severity
    Json.mkObj [
      ("severity", Json.str sev),
      ("pos", Json.mkObj [("line", toJson d.line), ("column", toJson d.col)]),
      ("endPos", Json.mkObj [("line", toJson d.endLine), ("column", toJson d.endCol)]),
      ("data", Json.str d.message)
    ]
  let t1 ← IO.monoNanosNow
  let hasErr := allDiags.any (fun d => d.severity == "error")
  let mut respFields : List (String × Json) := [
    ("env", toJson (0 : Nat)),
    ("messages", Json.arr msgs),
    ("sorries", Json.arr sorries)
  ]
  if wantTactics then
    respFields := respFields ++ [("tactics", Json.arr tactics), ("infotree", Json.arr tactics)]
  writeResponse respPath <| Json.mkObj [
    ("ok", Json.bool (!hasErr)),
    ("has_errors", Json.bool hasErr),
    ("elab_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("response", Json.mkObj respFields),
    ("diagnostics", Json.arr (allDiags.map DiagEntry.encodeJson))
  ]

def elaborateTarget (ictx : Parser.InputContext) (fullText cacheKey : String) (prevId : Nat)
    (pstate : Parser.ModuleParserState) (cstate : Command.State) (staleProofs : Bool) (nextId : IO.Ref Nat) :
    IO (Option TargetElab) := do
  let (stx, _, _) := peekNextCommand ictx pstate cstate
  if Parser.isTerminalCommand stx then
    return none
  let (cp, trees) ← elabCheckpoint ictx fullText pstate cstate staleProofs nextId
  return some (TargetElab.ofCheckpoint ictx cacheKey prevId cstate.env cp trees)

/-- Every tactic step of the file with the keys of the goals before and after it, and the lists the steps are in.
Commands the parent elaborated while `recordSteps` was set have theirs at hand. -/
def runStepsChild (ictx : Parser.InputContext) (hdrParser : Parser.ModuleParserState) (base : Command.State)
    (cps : Array CmdCheckpoint) (prefixDiags : Array DiagEntry) (respPath : System.FilePath) : IO Unit := do
  let mut pstate := hdrParser
  let mut cstate := base
  let mut diags := prefixDiags
  let mut found : Array (Nat × CmdSteps) := #[]
  let mut again := 0
  for cp in cps do
    let steps ← match cp.steps? with
      | some s => pure s
      | none =>
        again := again + 1
        let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
        stepsOf ictx cp.cmdStartLine step.stx step.trees
    found := found.push (cp.cmdStartLine, steps)
    pstate := cp.parserAfter
    cstate := cp.stateAfter
  while true do
    let step ← stepOneCommand ictx pstate cstate (enableInfo := true)
    diags := diags ++ step.diags
    let line0 := firstLine ictx pstate step.stx
    found := found.push (line0, ← stepsOf ictx line0 step.stx step.trees)
    pstate := step.parserAfter
    cstate := cleanStateForCache step.stateAfter
    if step.isTerm then break
  let failed : Nat := found.foldl (init := 0) fun n x => n + x.2.failed
  let nanos : Nat := found.foldl (init := 0) fun n x => n + x.2.nanos
  let hasErr := diags.any (·.severity == "error")
  let at_ (line0 : Nat) (span : Array Nat) : Json := toJson #[span[0]! + line0, span[1]!, span[2]! + line0, span[3]!]
  writeResponse respPath <| Json.mkObj [
    ("ok", Json.bool (!hasErr)), ("has_errors", Json.bool hasErr),
    ("steps", Json.arr <| found.flatMap fun (l, c) => c.steps.map fun s => Json.mkObj [
      ("span", at_ l s.span), ("kind", Json.str s.kind), ("before", s.before), ("after", s.after)]),
    ("lists", Json.arr <| found.flatMap fun (l, c) => c.lists.map fun (kind, items) => Json.mkObj [
      ("kind", Json.str kind), ("items", Json.arr (items.map (at_ l)))]),
    ("failed_steps", toJson failed), ("elaborated_again", toJson again),
    ("key_ms", toJson (nanos.toFloat / 1000000.0)),
    ("diagnostics", Json.arr (diags.map DiagEntry.encodeJson))]

def runGoalsChild (target : TargetElab) (place : Place)
    (respPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let out ← match place.locate target with
    | .error msg =>
      pure <| Json.mkObj [
        ("ok", Json.bool false),
        ("cmd_start_line", toJson target.startLine),
        ("cmd_end_line", toJson target.endLine),
        ("error", Json.str msg),
        ("diagnostics", Json.arr (target.diags.map DiagEntry.encodeJson))
      ]
    | .ok (cand, where_) => do
      let gBefore ← formatGoalsBefore cand
      let gAfter ← formatGoalsAfter cand
      let tacStr := Format.pretty (← ppTactic cand.info cand.ctx)
      let t1 ← IO.monoNanosNow
      pure <| Json.mkObj <| where_ ++ [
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

/-- Whether `line` ends with a token that opens an indented block (`by`, `=>`, `do`, `:=`, ...). -/
def tryEndsWithOpener (line : String) : Bool :=
  let cs := (line.toList.reverse.dropWhile Char.isWhitespace).reverse
  let endsWith (w : String) (word : Bool) : Bool :=
    let ws := w.toList
    cs.length ≥ ws.length && cs.drop (cs.length - ws.length) == ws &&
      (!word || cs.length == ws.length || !(cs[cs.length - ws.length - 1]!.isAlphanum || cs[cs.length - ws.length - 1]! == '_'))
  endsWith ":=" false || endsWith "=>" false || endsWith "by" true || endsWith "do" true ||
    endsWith "then" true || endsWith "else" true || endsWith "with" true

/-- A block copied out of the file: a bare first line, then lines at the file's own indentation.

Read that way, the first line sits at `col`. A line that opens a block (ends in `by`, `=>`, ...) and is followed by
one indented no further would leave that block empty, so such text is written relative to its first line instead:
`have h : p := by\n  simp` at column 2 is `simp` inside the `by`, not a second tactic beside the `have`. -/
def tryLooksFileIndented (src : String) (col : Nat) : Bool :=
  let indent (l : String) := (l.toList.takeWhile (· == ' ')).length
  let blank (l : String) := l.all Char.isWhitespace
  match src.splitOn "\n" with
  | first :: rest@(_ :: _) => Id.run do
    unless indent first == 0 && rest.all (fun l => blank l || indent l ≥ col) do
      return false
    -- Each line at its column in the file, the first at `col`.
    let lines := (first, col) :: (rest.filter (!blank ·)).map (fun l => (l, indent l))
    let mut prev? : Option (String × Nat) := none
    for (l, c) in lines do
      if let some (p, pc) := prev? then
        if tryEndsWithOpener p && c ≤ pc then
          return false
      prev? := some (l, c)
    return true
  | _ => false

/-- Run `tacticSrc` on the goals of `snap`. Error messages stay in the result: `Tactic.tryCatch` does not
roll back the message log, unlike `TacticM`'s backtracking `catch`, and an `abortTactic` only follows an
error that was already logged.

A term that fails to elaborate inside the tactic is logged and replaced by `sorry`, as in a file and in the REPL,
and that logged error fails the tactic. Elaborating with `errToSorry` off would throw instead, and a tactic that
catches failures (`rw ... at *`, `try`, `first`, `any_goals`) would skip it and succeed where the file fails.

Agents write a multi-line block either relative to its first line or copied from the file, with only the
first line unindented; the second form parses only once the first line sits at `startCol`. The result says
whether that indent was added: then positions are file columns on every line, otherwise line 1 is relative. -/
def runTryTactic (snap : ProofSnapshot) (tacticSrc : String) (startCol : Nat) :
    IO (ProofSnapshot × Bool × Bool) := do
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
    Tactic.tryCatch (do Tactic.evalTactic stx; pure false) fun ex => do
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

def evalSingleTactic (snap : ProofSnapshot) (cand : TacticCandidate) (gBefore : Array String)
    (tacticSrc : String) : IO Json := do
  let t0 ← IO.monoNanosNow
  let elapsed : IO Float := do return ((← IO.monoNanosNow) - t0).toFloat / 1000000.0
  try
    let (snap', failed, prefixed) ← runTryTactic snap tacticSrc cand.startCol
    let mut msgDiags : Array DiagEntry := #[]
    for m in snap'.newMessages snap do
      msgDiags := msgDiags.push (tryDiagToFile cand prefixed (← messageToDiag m))
    let hasErr := failed || msgDiags.any (fun d => d.severity == "error")
    let remGoals := (← snap'.ppGoals).toArray.map (fun f => (toString f).trimAscii.toString)
    let common := [
      ("line", toJson cand.startLine),
      ("col", toJson cand.startCol),
      ("goals_before", Json.arr (gBefore.map Json.str)),
      ("diagnostics", Json.arr (msgDiags.map DiagEntry.encodeJson))]
    if hasErr then
      return Json.mkObj ([("ok", Json.bool false), ("status", Json.str "error")] ++ common ++
        [("elab_ms", toJson (← elapsed))])
    else if remGoals.isEmpty then
      let (closedOk, reason) ← verifyClosedSubgoals snap' cand.info.goalsBefore
      let kernelStatus ← if closedOk then checkRootGoalKernel snap' else pure reason
      let isClean := closedOk && (kernelStatus == "Completed")
      let inProgress ← if isClean then declsInProgress snap' cand.info.goalsBefore else pure #[]
      let notes := if inProgress.isEmpty then #[] else #[{
        severity := "warning", line := cand.startLine, col := cand.startCol
        endLine := cand.endLine, endCol := cand.endCol
        message := s!"recursive use of {", ".intercalate (inProgress.toList.map fun n => s!"`{n}`")}: \
          only a check of the whole declaration can tell whether the recursion ends"
        : DiagEntry }]
      return Json.mkObj ([
        ("ok", Json.bool isClean),
        ("status", Json.str (if isClean then "proved" else "error")),
        ("proof_status", Json.str kernelStatus),
        ("goals_after", Json.arr #[])] ++ common.dropLast ++
        [("diagnostics", Json.arr ((msgDiags ++ notes).map DiagEntry.encodeJson)), ("elab_ms", toJson (← elapsed))])
    else
      return Json.mkObj ([
        ("ok", Json.bool true),
        ("status", Json.str "ok"),
        ("goals_after", Json.arr (remGoals.map Json.str))] ++ common ++ [("elab_ms", toJson (← elapsed))])
  catch ex =>
    return Json.mkObj [
      ("ok", Json.bool false),
      ("status", Json.str "error"),
      ("line", toJson cand.startLine),
      ("goals_before", Json.arr (gBefore.map Json.str)),
      ("error", Json.str (ex.toString.trimAscii.toString)),
      ("elab_ms", toJson (← elapsed))
    ]

def runTryChild (target : TargetElab) (place : Place) (tacticSrc : String)
    (respPath : System.FilePath) : IO Unit := do
  let out ← match place.locate target with
    | .error msg =>
      pure <| Json.mkObj [
        ("ok", Json.bool false),
        ("status", Json.str "error"),
        ("error", Json.str msg),
        ("diagnostics", Json.arr (target.diags.map DiagEntry.encodeJson))
      ]
    | .ok (cand, where_) => do
      let gBefore ← formatGoalsBefore cand
      let snap ← ProofSnapshot.create cand.ctx target.envBefore target.envAfter cand.info
      let snap := match ← requestCancelRef.get with
        | some tk => { snap with coreContext := { snap.coreContext with cancelTk? := some tk } }
        | none => snap
      let res ← evalSingleTactic snap cand gBefore tacticSrc
      pure <| where_.foldl (fun r (k, v) => r.setObjVal! k v) res
  writeResponse respPath out

/-- A tactic of a `try_many` that is still running: in a forked sub-child (`pid`), or, in no-fork mode, as a task
of this process that `cancel` stops at its next check for interruption. -/
structure ActiveSubTry where
  idx      : Nat
  pid      : UInt32
  task?    : Option (Task (Except IO.Error Json)) := none
  cancel?  : Option IO.CancelToken := none
  tactic   : String
  subPath  : System.FilePath
  startNs  : Nat

/-- Stop a running tactic: kill its sub-child, or cancel its task. A cancelled task runs on until Lean checks
for interruption (`checkSystem`, in every `whnf`, `isDefEq` and `simp` step); its result is dropped. -/
def ActiveSubTry.stop (job : ActiveSubTry) : IO Unit := do
  if let some tk := job.cancel? then
    tk.set
  else
    leanboostKillPid job.pid
    try IO.FS.removeFile job.subPath catch _ => pure ()

/-- The result of a tactic that has finished, or none while it runs. -/
def ActiveSubTry.poll (job : ActiveSubTry) : IO (Option (Option Json)) := do
  if let some task := job.task? then
    unless ← IO.hasFinished task do
      return none
    return some <| match task.get with
      | .ok r => some r
      | .error _ => none
  let st ← leanboostTryWaitpid job.pid
  if st == 0 then
    return none
  unless ← job.subPath.pathExists do
    return some none
  let rawStr ← IO.FS.readFile job.subPath
  try IO.FS.removeFile job.subPath catch _ => pure ()
  return some (Json.parse rawStr).toOption

def compactSubTryResult (idx : Nat) (tactic : String) (raw : Json) : Json := Id.run do
  let .ok obj := raw.getObj? | return Json.mkObj [
    ("index", toJson idx), ("tactic", Json.str tactic),
    ("ok", Json.bool false), ("status", Json.str "error"),
    ("error", Json.str "malformed tactic result")]
  -- Drop duplicated `goals_before`, `line`, `col` (reported once at top level)
  let kept := obj.toArray.toList.filter fun (k, _) => k != "goals_before" && k != "line" && k != "col"
  return Json.mkObj ([("index", toJson idx), ("tactic", Json.str tactic)] ++ kept)

/-- Append `j` as one line to `path`: the stream of a `try_many` that a client reads while it runs. -/
def appendJsonLine (path : System.FilePath) (j : Json) : IO Unit := do
  let h ← IO.FS.Handle.mk path .append
  h.putStr (j.compress ++ "\n")
  h.flush

/-- A tactic's result as a stream line: `event` and the milliseconds since the batch started, then its fields. -/
def streamResultLine (item : Json) (tMs : Float) : Json :=
  let fields := match item.getObj? with
    | .ok obj => obj.toArray.toList
    | .error _ => []
  Json.mkObj ([("event", Json.str "result"), ("t_ms", toJson tMs)] ++ fields)

/-- Run `tactics` against the goal at `targetLine`, up to `maxParallel` at a time.

With `stream`, each tactic's result is appended to `{respPath}.stream` as it is known, after a first `start`
line with the goals; every tactic gets exactly one line, cancelled ones included. While it runs, a file at
`{respPath}.cancel` stops the tactics still running and leaves the rest unstarted, all reported `cancelled`. -/
def runTryManyChild (target : TargetElab) (place : Place)
    (tactics : Array String) (perTacticTimeoutMs : Nat) (stopOnProved : Bool) (maxParallel : Nat)
    (respPath : System.FilePath) (stream : Bool := false) : IO Unit := do
  let noFork ← noForkMode
  -- Create our own process group so parent timeout SIGKILLs the whole group, and sub-children get PDEATHSIG.
  unless noFork do
    leanboostSetpgidSelf
  let t0 ← IO.monoNanosNow
  let (cand, where_) ← match place.locate target with
    | .ok found => pure found
    | .error msg =>
      writeResponse respPath <| Json.mkObj [
        ("ok", Json.bool false),
        ("status", Json.str "error"),
        ("error", Json.str msg),
        ("diagnostics", Json.arr (target.diags.map DiagEntry.encodeJson)),
        ("results", Json.arr #[])
      ]
      return
  if tactics.isEmpty then
    writeResponse respPath <| Json.mkObj [
      ("ok", Json.bool false),
      ("status", Json.str "error"),
      ("error", Json.str "try_many requires at least one tactic"),
      ("results", Json.arr #[])
    ]
    return
  let gBefore ← formatGoalsBefore cand
  let streamPath := System.FilePath.mk s!"{respPath}.stream"
  let cancelPath := System.FilePath.mk s!"{respPath}.cancel"
  let emit (item : Json) : IO Unit := do
    if stream then
      let t ← IO.monoNanosNow
      appendJsonLine streamPath (streamResultLine item ((t - t0).toFloat / 1000000.0))
  if stream then
    appendJsonLine streamPath <| Json.mkObj [
      ("event", Json.str "start"), ("line", toJson cand.startLine), ("col", toJson cand.startCol),
      ("goals_before", Json.arr (gBefore.map Json.str))]
  let snap ← ProofSnapshot.create cand.ctx target.envBefore target.envAfter cand.info

  let par := max 1 (min 8 maxParallel)
  let timeoutNs := (max 100 perTacticTimeoutMs) * 1000000
  let mut slots : Array (Option Json) := Array.replicate tactics.size none
  let mut active : Array ActiveSubTry := #[]
  let mut nextIdx : Nat := 0
  let mut provedIdx? : Option Nat := none
  let mut provedTactic? : Option String := none
  let mut cancelled := false

  while (nextIdx < tactics.size && !(stopOnProved && provedIdx?.isSome) && !cancelled) || !active.isEmpty do
    -- A client that has what it needs from the stream asks to stop the rest.
    if stream && !cancelled && (← cancelPath.pathExists) then
      cancelled := true
      for job in active do
        job.stop
        let item := Json.mkObj [
          ("index", toJson job.idx), ("tactic", Json.str job.tactic),
          ("ok", Json.bool false), ("status", Json.str "cancelled")]
        slots := slots.set! job.idx (some item)
        emit item
      active := #[]
      break
    -- Launch new tactics up to `par`
    while nextIdx < tactics.size && active.size < par && !(stopOnProved && provedIdx?.isSome) do
      let i := nextIdx
      nextIdx := nextIdx + 1
      let tac := tactics[i]!
      let subPath := System.FilePath.mk s!"{respPath}.sub.{i}"
      let nowNs ← IO.monoNanosNow
      if noFork then
        let tk ← IO.CancelToken.new
        let snapTk := { snap with coreContext := { snap.coreContext with cancelTk? := some tk } }
        let task ← IO.asTask (evalSingleTactic snapTk cand gBefore tac) Task.Priority.dedicated
        let job : ActiveSubTry :=
          { idx := i, pid := 0, task? := some task, cancel? := some tk, tactic := tac, subPath, startNs := nowNs }
        active := active.push job
        continue
      let cpid ← leanboostFork
      if cpid == 0 then
        leanboostSetPdeathsig
        leanboostResetTaskManager
        let r ← evalSingleTactic snap cand gBefore tac
        writeResponse subPath r
        leanboostExitNow 0
      if cpid == 0xffffffff then
        let item := Json.mkObj [
          ("index", toJson i), ("tactic", Json.str tac),
          ("ok", Json.bool false), ("status", Json.str "error"),
          ("error", Json.str "fork() failed for tactic candidate")
        ]
        slots := slots.set! i (some item)
        emit item
      else
        active := active.push { idx := i, pid := cpid, tactic := tac, subPath, startNs := nowNs }

    if active.isEmpty then
      break

    let nowNs ← IO.monoNanosNow
    let mut stillActive : Array ActiveSubTry := #[]
    let mut anyFinished := false
    for job in active do
      if let some raw? ← job.poll then
        anyFinished := true
        let item : Json := match raw? with
          | some parsed => compactSubTryResult job.idx job.tactic parsed
          | none => Json.mkObj [
              ("index", toJson job.idx), ("tactic", Json.str job.tactic),
              ("ok", Json.bool false), ("status", Json.str "crash"),
              ("error", Json.str "tactic worker exited without output")
            ]
        slots := slots.set! job.idx (some item)
        emit item
        if provedIdx?.isNone && (item.getObjValAs? String "status").toOption == some "proved" then
          provedIdx? := some job.idx
          provedTactic? := some job.tactic
      else if nowNs - job.startNs >= timeoutNs then
        anyFinished := true
        job.stop
        let elapsedMs := (nowNs - job.startNs).toFloat / 1000000.0
        let item := Json.mkObj [
          ("index", toJson job.idx), ("tactic", Json.str job.tactic),
          ("ok", Json.bool false), ("status", Json.str "timeout"),
          ("error", Json.str s!"Tactic timed out after {perTacticTimeoutMs} ms"),
          ("elab_ms", toJson elapsedMs)
        ]
        slots := slots.set! job.idx (some item)
        emit item
      else
        stillActive := stillActive.push job
    active := stillActive

    -- If a proof closed all goals and stopOnProved is set, stop the remaining tactics immediately
    if stopOnProved && provedIdx?.isSome && !active.isEmpty then
      for job in active do
        job.stop
        let item := Json.mkObj [
          ("index", toJson job.idx), ("tactic", Json.str job.tactic),
          ("ok", Json.bool false), ("status", Json.str "cancelled")
        ]
        slots := slots.set! job.idx (some item)
        emit item
      active := #[]
      break

    if !anyFinished && !active.isEmpty then
      IO.sleep 5

  let mut results : Array Json := #[]
  let mut anyOk := false
  let mut allTimeout := true
  for i in [:tactics.size] do
    let entry ← match slots[i]! with
      | some j => pure j
      | none => do
        -- Never started: stopped by a proof or by the client before its turn.
        let item := Json.mkObj [
          ("index", toJson i), ("tactic", Json.str tactics[i]!),
          ("ok", Json.bool false), ("status", Json.str "cancelled")
        ]
        emit item
        pure item
    if (entry.getObjValAs? Bool "ok").toOption == some true then
      anyOk := true
    let st := (entry.getObjValAs? String "status").toOption.getD "error"
    if st != "timeout" then
      allTimeout := false
    results := results.push entry

  let overallStatus :=
    if provedIdx?.isSome then "proved"
    else if anyOk then "ok"
    else if allTimeout then "timeout"
    else "error"
  let t1 ← IO.monoNanosNow
  writeResponse respPath <| Json.mkObj <| where_ ++ [
    ("ok", Json.bool (provedIdx?.isSome || anyOk)),
    ("status", Json.str overallStatus),
    ("line", toJson cand.startLine),
    ("col", toJson cand.startCol),
    ("goals_before", Json.arr (gBefore.map Json.str)),
    ("proved_index", match provedIdx? with | some i => toJson i | none => Json.null),
    ("proved_tactic", match provedTactic? with | some t => Json.str t | none => Json.null),
    ("results", Json.arr results),
    ("elab_ms", toJson ((t1 - t0).toFloat / 1000000.0)),
    ("cancelled", Json.bool cancelled)
  ]

private def elabLookupOnce (env : Environment) (src : String) (candidates? : Option (Array String)) :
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
            let nk := NormScan.computeNormKey tv.levelParams tv.type
            let nks := NormScan.computeNormKeysAnyLevelOrder tv.levelParams tv.type
            let algebra ← match candidates? with
              | none => pure []
              | some cs => do
                let s? ← AlgebraKey.ofTheorem tv.type (← IO.mkRef {})
                let ctx : ContextInfo := { env, fileMap := default, options := opts, ngen := {} }
                let generals ← ctx.runMetaM {} (AlgebraKey.generalStatements tv.type)
                let checked ← if cs.isEmpty && !(s?.any (·.identity)) then pure Json.null else
                  ctx.runMetaM {} (AlgebraKey.checkCandidates tv.levelParams tv.type cs).run'
                pure [("algebra_key", (s?.map fun s => toJson s.stored).getD .null),
                  ("general_keys", toJson (generals.filter (!·.identity) |>.map (·.stored))),
                  ("identity", Json.bool (s?.any (·.identity))), ("algebra", checked)]
            thms := thms.push <| Json.mkObj <| algebra ++ [
              ("decl_name", Json.str userName.toString),
              ("norm_key", Json.str nk),
              ("norm_keys", Json.arr (nks.map Json.str)),
              ("level_params", Json.arr (tv.levelParams.toArray.map (Json.str ∘ Name.toString)))
            ]
  return (!hasErr && !thms.isEmpty, thms, diags)

/-- Elaborate the lookup statement `src` in `env` and write the answer. -/
def answerLookup (env : Environment) (usedFileEnv : Bool) (src : String) (candidates? : Option (Array String))
    (respPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let (ok, thms, diags) ← elabLookupOnce env src candidates?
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

/-- A lookup against the worker's imports alone. -/
def runLookupChild (baseEnv : Environment) (src : String) (candidates? : Option (Array String))
    (respPath : System.FilePath) : IO Unit := do
  answerLookup baseEnv false src candidates? respPath

/-- A lookup against the file as it is on disk: the parent has brought its checkpoints up to date, and the
commands after the last one are elaborated here, so the statement sees every declaration of the file. -/
def runLookupInFileChild (ictx : Parser.InputContext) (pstate0 : Parser.ModuleParserState)
    (cstate0 : Command.State) (src : String) (candidates? : Option (Array String)) (respPath : System.FilePath) :
    IO Unit := do
  let mut pstate := pstate0
  let mut cstate := cstate0
  while true do
    let step ← stepOneCommand ictx pstate cstate (enableInfo := false)
    pstate := step.parserAfter
    cstate := step.stateAfter
    if step.isTerm then
      break
  answerLookup cstate.env true src candidates? respPath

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

/-- The cached versions of `relPath` in per-file caches ordered least recently checked first. -/
def cachedVersions (caches : Array (String × Array FileCache)) (relPath : String) : Array FileCache :=
  ((caches.find? (·.1 == relPath)).map (·.2)).getD #[]

/-- Store `relPath`'s versions as the most recently checked file, keeping the last `maxFiles` files. -/
def storeVersions (caches : Array (String × Array FileCache)) (maxFiles : Nat) (relPath : String)
    (vs : Array FileCache) : Array (String × Array FileCache) :=
  let caches := (caches.filter (·.1 != relPath)).push (relPath, vs)
  caches.extract (caches.size - maxFiles) caches.size

structure HeaderConfig where
  headerSrc    : String
  initFileName : String := "<header>"
  mainModName  : Name := .anonymous
  pkgId?       : Option PkgId := none
  rawOpts      : Options := {}
  fullImports  : Bool := false

structure ReadySession where
  baseEnv      : Environment
  baseSpec     : HeaderSpec
  headerDiags  : Array DiagEntry
  baseCmdState : Command.State
  allowSplice  : Bool
  readyJson    : Json

structure SessionMut where
  fileCaches       : Array (String × Array FileCache) := #[]
  /-- Files whose checkpoints are kept, least recently checked dropped first; each request may set it (`max_files`). -/
  maxFiles         : Nat := 4
  /-- `fileBaseState` of the modules checked last, the latest first; at most `maxFiles`. -/
  fileBases        : Array (Name × Command.State) := #[]
  target?          : Option TargetElab := none
  tailJob?         : Option TailJob := none
  toMark           : Array Environment := #[]
  unsealedAdvances : Nat := 0

unsafe def initSession (cfg : HeaderConfig) : IO ReadySession := do
  let t0 ← IO.monoNanosNow
  let initCtx := Parser.mkInputContext cfg.headerSrc cfg.initFileName
  let (hdrStx, _, hdrParseMsgs) ← Parser.parseHeader initCtx
  let hdrStx : HeaderSyntax := hdrStx
  let baseSpec := makeHeaderSpec hdrStx
  let importArts ← if cfg.fullImports then pure ({} : NameMap ImportArtifacts) else buildImportArts hdrStx
  -- Native code comes only from `LD_PRELOAD`, or `DYLD_INSERT_LIBRARIES` on macOS (see `local_engine.py`).
  let native := !((← IO.getEnv "LD_PRELOAD").getD "").isEmpty ||
    !((← IO.getEnv "DYLD_INSERT_LIBRARIES").getD "").isEmpty
  let hdrOpts := syncOpts cfg.rawOpts
  let initOpts := if native && hdrStx.isModule then Elab.inServer.set hdrOpts true else hdrOpts
  let (baseEnv, hdrElabMsgs) ← processHeader hdrStx.startPos hdrStx.imports hdrStx.isModule hdrOpts
    initOpts hdrParseMsgs initCtx cfg.mainModName cfg.pkgId? importArts hdrStx
  let parentOpts := syncOpts (← Language.Lean.reparseOptions cfg.rawOpts)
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
    ("ok", Json.bool true),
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
  let baseCmdState := cleanStateForCache (Command.mkState baseEnv {} parentOpts)
  let allowSplice := (← IO.getEnv "LEANBOOST_CHECK_EXACT") != some "1"
  return { baseEnv, baseSpec, headerDiags, baseCmdState, allowSplice, readyJson }

/-- `x`, a term of a structure type, with the field `field` replaced by `f` of its value. Unlike `{ x with .. }` this
also works for a private field, which `field` names without its private prefix. -/
def withFieldModified (x : Expr) (field : Name) (f : Expr → MetaM Expr) : MetaM Expr := do
  let .const struct us := (← Meta.whnf (← Meta.inferType x)).getAppFn | throwError "not a structure: {x}"
  let ctor := getStructureCtor (← getEnv) struct
  let fields := getStructureFields (← getEnv) struct
  unless fields.any (privateToUserName · == field) do throwError "{struct} has no field {field}"
  let args ← fields.mapIdxM fun i n => do
    let value := mkProj struct i x
    if privateToUserName n == field then f value else pure value
  return mkAppN (mkConst ctor.name us) args

/-- `Environment → IO.Ref (NameMap NonScalar) → Environment`: the environment with another map of realizations for
imported declarations. Lean has no function for it, and the fields are private. -/
elab "with_import_realizations%" : term => do
  Meta.withLocalDeclD `env (mkConst ``Environment) fun env => do
    let refType ← Term.elabType (← `(IO.Ref (NameMap NonScalar)))
    Meta.withLocalDeclD `ref refType fun ref => do
      let env' ← withFieldModified env `importRealizationCtx? fun ctx? => do
        let ctxType := (← Meta.whnf (← Meta.inferType ctx?)).appArg!
        let g ← Meta.withLocalDeclD `ctx ctxType fun ctx => do
          Meta.mkLambdaFVars #[ctx] (← withFieldModified ctx `realizeMapRef fun _ => pure ref)
        Meta.mkAppM ``Option.map #[g, ctx?]
      Meta.mkLambdaFVars #[env, ref] env'

/-- The state a file's first command starts from. The declarations Lean makes on demand for an imported one (`realizeConst`:
an equation lemma that `simp [f]` asks for) are kept in a map that all states of the session share, and the private ones
are named after the module that asked first. So each file gets a map of its own, as in a `lean` process: with one of
another module, Lean finds the same lemma under two names and panics. A file keeps its map from check to check. -/
def ReadySession.fileBaseState (s : ReadySession) (stateRef : IO.Ref SessionMut) (modName : Name) : IO Command.State := do
  if modName.isAnonymous then return s.baseCmdState
  let st ← stateRef.get
  let base ← match st.fileBases.find? (·.1 == modName) with
    | some (_, base) => pure base
    | none =>
      let env := s.baseCmdState.env.setMainModule modName
      pure { s.baseCmdState with env := with_import_realizations% env (← IO.mkRef {}) }
  let others := st.fileBases.filter (·.1 != modName)
  stateRef.set { st with fileBases := (#[(modName, base)] ++ others).extract 0 st.maxFiles }
  return base

def postWaitMaintenance (stateRef : IO.Ref SessionMut) (nextId : IO.Ref Nat) (cpid : UInt32) (st : UInt32)
    (inputReady : IO Bool) : IO Unit := do
  let tailBudgetNs : Nat := 10_000_000_000
  let mut stMut ← stateRef.get
  let maxFiles := stMut.maxFiles
  if let some job := stMut.tailJob? then
    if job.pid == cpid then
      stMut := { stMut with tailJob? := none }
      let ranNs := (← IO.monoNanosNow) - job.forkedAt
      if st == 0 && ranNs ≤ tailBudgetNs && !(← inputReady) then
        let vs := cachedVersions stMut.fileCaches job.cacheKey
        if let some v := vs[0]? then
          if v.text == job.text && ((v.cps.back?.map (·.id)).getD 0) == job.prevId then
            if let some (cp, trees) ← elabTail job nextId then
              stMut := { stMut with
                fileCaches := storeVersions stMut.fileCaches maxFiles job.cacheKey (vs.set! 0 { v with cps := v.cps.push cp })
                target? := some (TargetElab.ofCheckpoint job.ictx job.cacheKey job.prevId job.cstate.env cp trees)
                toMark := stMut.toMark.push cp.stateAfter.env
                unsealedAdvances := stMut.unsealedAdvances + 1 }
  if !stMut.toMark.isEmpty && !(← inputReady) then
    discard <| leanboostMarkDeepAll stMut.toMark
    stMut := { stMut with toMark := #[] }
    if stMut.unsealedAdvances >= 8 then
      discard <| leanboostSealHeap
      stMut := { stMut with unsealedAdvances := 0 }
  stateRef.set stMut

private def forkFailedAck : Json :=
  Json.mkObj [("forked", Json.bool false), ("error", Json.str "fork() failed")]

/-- Milliseconds as seconds for a message: `2000` is `2`, `300` is `0.3`. -/
def fmtSeconds (ms : Nat) : String :=
  let frac := (toString (1000 + ms % 1000)).drop 1 |>.toString
  let frac := (frac.toList.reverse.dropWhile (· == '0')).reverse
  if frac.isEmpty then toString (ms / 1000) else s!"{ms / 1000}.{String.ofList frac}"

/-- Run a request's `body`, which writes the response to `respPath`: in a fork, so this process keeps its state
whatever the body does and a runaway request can be killed alone, or here in no-fork mode (`noForkMode`).
Returns the child's PID, 0 when the body ran here, or `0xffffffff` when `fork()` failed. -/
def runChild (respPath : System.FilePath) (timeout : Nat × Nat) (body : IO Unit) : IO UInt32 := do
  if ← noForkMode then
    -- `timeout`: the request's limit (ms, 0 for none) and when it arrived (`IO.monoMsNow`).
    let (timeoutMs, arrivedMs) := timeout
    let deadline := arrivedMs + timeoutMs
    if timeoutMs > 0 && (← IO.monoMsNow) ≥ deadline then
      -- Bringing the file's earlier commands up to date took the time: they stay cached for the next request.
      writeResponse respPath (Json.mkObj [
        ("ok", Json.bool false), ("status", Json.str "timeout"),
        ("error", Json.str s!"the file's commands before this request took longer than its timeout \
          ({fmtSeconds timeoutMs}s); they are cached for the next request")])
      return 0xfffffffe
    let tk ← IO.CancelToken.new
    let done ← IO.mkRef false
    if timeoutMs > 0 then
      discard <| IO.asTask (prio := .dedicated) do
        while !(← done.get) && (← IO.monoMsNow) < deadline do
          IO.sleep 20
        unless ← done.get do tk.set
    requestCancelRef.set (some tk)
    try body catch ex =>
      writeResponse respPath (Json.mkObj [
        ("ok", Json.bool false), ("status", Json.str "error"), ("error", Json.str ex.toString)])
    requestCancelRef.set none
    done.set true
    -- Lean drops an interrupted command without a message: a result after the deadline is not one to report.
    if ← tk.isSet then
      writeResponse respPath (Json.mkObj [
        ("ok", Json.bool false), ("status", Json.str "timeout"),
        ("error", Json.str s!"Timed out after {fmtSeconds timeoutMs}s")])
      return 0xfffffffe
    return 0
  let cpid ← leanboostFork
  if cpid == 0 then
    leanboostResetTaskManager
    try
      body
      leanboostExitNow 0
    catch ex =>
      IO.eprintln s!"request child failed: {ex}"
      leanboostExitNow 1
  return cpid

/-- The reply to a request `runChild` ran: wait for child `cpid`, or, when it ran here (0, or `0xfffffffe` past its
deadline), read the response. -/
def childAck (cpid : UInt32) (extra : List (String × Json)) : Json :=
  if cpid == 0 || cpid == 0xfffffffe then
    Json.mkObj ([("forked", Json.bool false), ("done", Json.bool true), ("timed_out", Json.bool (cpid != 0))] ++ extra)
  else Json.mkObj ([("forked", Json.bool true), ("pid", toJson cpid.toNat)] ++ extra)

def dispatchRequest (sess : ReadySession) (stateRef : IO.Ref SessionMut) (nextId : IO.Ref Nat)
    (reqJson : Json) (respPath : System.FilePath) : IO Json := do
  let maxVersions := 3
  let str (k : String) (dflt : String := "") : String := (reqJson.getObjValAs? String k).toOption.getD dflt
  let op := str "op"
  -- Seconds, as a number; 0 or absent: no deadline here (a forked child is killed from outside instead).
  let timeoutMs : Nat := match (reqJson.getObjValAs? Float "timeout").toOption with
    | some t => (t * 1000.0).toUInt64.toNat
    | none => ((reqJson.getObjValAs? Nat "timeout").toOption.getD 0) * 1000
  let timeoutMs := (timeoutMs, ← IO.monoMsNow)
  let inlineText? := (reqJson.getObjValAs? String "text").toOption
  let isOverlay := (reqJson.getObjValAs? Bool "overlay").toOption.getD false

  -- Of a lookup by algebra key: the theorems to check, none the first time.
  let candidates? := (reqJson.getObjValAs? (Array String) "candidates").toOption
  -- With a `file_path` or inline `text`, a lookup goes through the file's sync below, as a check does.
  if op == "lookup" && (str "file_path").isEmpty && inlineText?.isNone then
    let cpid ← runChild respPath timeoutMs (runLookupChild sess.baseEnv (str "src") candidates? respPath)
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid []

  let filePath := str "file_path"
  let relPath := str "rel_path" (if filePath.isEmpty then "<snippet>" else filePath)
  let cacheKey := str "cache_key" relPath
  let sourceText ← match inlineText? with
    | some txt => pure txt
    | none =>
      try
        pure (← IO.FS.readFile (System.FilePath.mk filePath))
      catch ex =>
        return Json.mkObj [("forked", Json.bool false), ("error", Json.str ex.toString)]

  let ictx := Parser.mkInputContext sourceText relPath
  -- Parser offsets refer to its input, which can differ from the source at CRLF line endings.
  let fullText := ictx.inputString
  let (hdrCur, hdrParser, hdrParseMsgs) ← Parser.parseHeader ictx
  if hdrParseMsgs.hasErrors then
    let mut pdiags : Array DiagEntry := #[]
    for m in hdrParseMsgs.toList do
      pdiags := pdiags.push (← messageToDiag m)
    let msgs := pdiags.map fun d => Json.mkObj [
      ("severity", Json.str d.severity),
      ("pos", Json.mkObj [("line", toJson d.line), ("column", toJson d.col)]),
      ("endPos", Json.mkObj [("line", toJson d.endLine), ("column", toJson d.endCol)]),
      ("data", Json.str d.message)
    ]
    let extra := if op == "kimina_check" then
      [("response", Json.mkObj [("env", toJson (0 : Nat)), ("messages", Json.arr msgs), ("sorries", Json.arr #[])])]
    else []
    writeResponse respPath (Json.mkObj ([
      ("ok", Json.bool false),
      ("has_errors", Json.bool true),
      ("diagnostics", Json.arr (pdiags.map DiagEntry.encodeJson))
    ] ++ extra))
    return Json.mkObj [("forked", Json.bool false), ("done", Json.bool true)]

  let curSpec := makeHeaderSpec hdrCur
  let allowEmptyHdr := (reqJson.getObjValAs? Bool "allow_empty_header").toOption.getD false
  if curSpec != sess.baseSpec && !(allowEmptyHdr && curSpec.imports.isEmpty && !curSpec.isModule) then
    return Json.mkObj [("forked", Json.bool false), ("header_changed", Json.bool true)]

  let fileBase ← sess.fileBaseState stateRef (str "module_name").toName
  if op == "kimina_check" then
    let cpid ← runChild respPath timeoutMs (runKiminaChild ictx hdrParser fileBase sess.headerDiags (str "infotree") respPath)
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid []

  if op == "steps" then
    recordSteps.set true

  let freshProfile := op == "profile" && ((reqJson.getObjValAs? Bool "fresh").toOption.getD false)
  if freshProfile then
    let cpid ← runChild respPath timeoutMs (runProfileChild ictx fullText hdrParser fileBase sess.headerDiags #[] respPath)
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid [
      ("cached_cmds", toJson 0), ("added_cmds", toJson 0), ("reused_cmds", toJson 0), ("sync_ms", toJson (0.0 : Float))]

  let stMut0 ← stateRef.get
  let stMut0 := match (reqJson.getObjValAs? Nat "max_files").toOption with
    | some n => { stMut0 with maxFiles := max 1 n }
    | none => stMut0
  let maxFiles := stMut0.maxFiles
  let versions := cachedVersions stMut0.fileCaches cacheKey
  -- `interface` runs on `staleProofs` states too: it reads each constant from the state of the command that
  -- declared it (`fileConstant?`), which is current. Not on `staleAxioms` ones, where a later proof elaborated
  -- afresh could use an auxiliary lemma the edit added, and it splices only when an edit kept those.
  let opVersions :=
    if op == "interface" then
      versions.map fun v => { v with cps := v.cps.extract 0 ((v.cps.findIdx? (·.staleAxioms)).getD v.cps.size) }
    else
      versions
  let opAllowSplice := sess.allowSplice
  let targetLine? : Option Nat :=
    if op == "goals" || op == "try" || op == "try_many" then (reqJson.getObjValAs? Nat "line").toOption else none
  let tSync ← IO.monoNanosNow
  let res ← syncCheckpoints ictx fullText cacheKey hdrParser fileBase opVersions targetLine? opAllowSplice nextId
    (sameInternals := op == "interface")
  let tSynced ← IO.monoNanosNow
  -- A goals/try sync stops at its target. Stored as a version after an edit above the target, it
  -- would push out a version whose suffix the next check can still splice.
  let stored := targetLine?.isNone || res.reused > 0 || res.extendsBase
  let mut stMut := stMut0
  if stored then
    let saved? := versions.find? (·.saved)
    let current : FileCache := {
      text := fullText, cps := res.cps
      saved := !isOverlay || saved?.any (·.text == fullText) }
    let recent := (versions.filter (·.text != fullText)).extract 0 (maxVersions - 1)
    let mut older := if isOverlay then recent else recent.map fun v => { v with saved := false }
    if isOverlay && !current.saved && !(older.any (·.saved)) then
      if let some saved := saved? then
        older := (older.extract 0 (maxVersions - 2)).push saved
    stMut := { stMut with fileCaches := storeVersions stMut.fileCaches maxFiles cacheKey (#[current] ++ older) }
  if res.added > 0 then
    if let some lastCp := res.cps.back? then
      stMut := { stMut with toMark := stMut.toMark.push lastCp.stateAfter.env }
    stMut := { stMut with unsealedAdvances := stMut.unsealedAdvances + res.added }
  if targetLine?.isNone then
    if let some t := res.target? then
      stMut := { stMut with target? := some t }
  let cps := res.cps
  let counts := [("cached_cmds", toJson res.prefixKept), ("added_cmds", toJson res.added),
    ("reused_cmds", toJson res.reused), ("sync_ms", toJson ((tSynced - tSync).toFloat / 1000000.0))]

  match op, targetLine? with
  | "check", _ =>
    let prefDiags := cps.foldl (fun acc cp => acc ++ cp.diags) sess.headerDiags
    let pstateStart := (cps.back?.map (·.parserAfter)).getD hdrParser
    let cstateStart := (cps.back?.map (·.stateAfter)).getD fileBase
    let tFork ← IO.monoNanosNow
    let cpid ← runChild respPath timeoutMs (runCheckChild ictx pstateStart cstateStart prefDiags fileBase.scopes.head!.opts respPath)
    if cpid == 0xffffffff then
      stateRef.set stMut
      return forkFailedAck
    if stored then
      stMut := { stMut with tailJob? := some {
        pid := cpid, forkedAt := tFork, cacheKey, text := fullText, ictx
        pstate := pstateStart, cstate := cstateStart, prevId := ((cps.back?.map (·.id)).getD 0)
        staleProofs := cps.back?.any (·.staleProofs) } }
    stateRef.set stMut
    return childAck cpid counts
  | "profile", _ =>
    let prefDiags := cps.foldl (fun acc cp => acc ++ cp.diags) sess.headerDiags
    let mutableEnd := res.prefixKept + res.added
    let mut prefProfs : Array CmdProfile := #[]
    let mut idx := 0
    for cp in cps do
      if !cp.isTerminal then
        let wasCached := idx < res.prefixKept || idx >= mutableEnd
        prefProfs := prefProfs.push (cp.toProfile wasCached)
      idx := idx + 1
    let pstateStart := (cps.back?.map (·.parserAfter)).getD hdrParser
    let cstateStart := (cps.back?.map (·.stateAfter)).getD fileBase
    let tFork ← IO.monoNanosNow
    let cpid ← runChild respPath timeoutMs (runProfileChild ictx fullText pstateStart cstateStart prefDiags prefProfs respPath)
    if cpid == 0xffffffff then
      stateRef.set stMut
      return forkFailedAck
    if stored then
      stMut := { stMut with tailJob? := some {
        pid := cpid, forkedAt := tFork, cacheKey, text := fullText, ictx
        pstate := pstateStart, cstate := cstateStart, prevId := ((cps.back?.map (·.id)).getD 0)
        staleProofs := cps.back?.any (·.staleProofs) } }
    stateRef.set stMut
    return childAck cpid counts
  | "steps", _ =>
    stateRef.set stMut
    let prefDiags := cps.foldl (fun acc cp => acc ++ cp.diags) sess.headerDiags
    let cpid ← runChild respPath timeoutMs (runStepsChild ictx hdrParser fileBase cps prefDiags respPath)
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid counts
  | "interface", _ =>
    stateRef.set stMut
    let prefDiags := cps.foldl (fun acc cp => acc ++ cp.diags) sess.headerDiags
    let pstateStart := (cps.back?.map (·.parserAfter)).getD hdrParser
    let cstateStart := (cps.back?.map (·.stateAfter)).getD fileBase
    let cpid ← runChild respPath timeoutMs <| runInterfaceChild ictx pstateStart cstateStart fileBase.env
      (cps.map fun cp => (cp.decls, cp.attrs)) (cps.map (·.stateAfter.env)) (cps.filterMap (·.example?)) prefDiags respPath
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid counts
  | "goals", some lineNo | "try", some lineNo | "try_many", some lineNo =>
    -- The target is the first command that ends after `lineNo` (its successor starts later).
    let j := (cps.findIdx? (·.endLine > lineNo)).getD cps.size
    let prev? := if j == 0 then none else cps[j - 1]?
    let prevId := (prev?.map (·.id)).getD 0
    let pstate := (prev?.map (·.parserAfter)).getD hdrParser
    let cstate := (prev?.map (·.stateAfter)).getD fileBase
    let (_, pNext, _) := peekNextCommand ictx pstate cstate
    let startB := pstate.pos.byteIdx
    let slice := sliceBytes fullText startB pNext.pos.byteIdx
    let cached? := stMut.target?.filter fun t =>
      t.cacheKey == cacheKey && t.prevId == prevId && t.startByte == startB && t.cmdSlice == slice
    let targetHit := cached?.isSome
    let found? ← match cached? with
      | some t => pure (some t)
      | none => elaborateTarget ictx fullText cacheKey prevId pstate cstate (prev?.any (·.staleProofs)) nextId
    let some target := found?
      | stateRef.set stMut
        let hint := match cps.back? with
          | some lastCp =>
            let lastStart := (ictx.fileMap.toPosition ⟨lastCp.startByte⟩).line
            s!" (last command spans lines {lastStart}-{lastCp.endLine})"
          | none => ""
        writeResponse respPath (Json.mkObj [
          ("ok", Json.bool false), ("status", Json.str "error"),
          ("error", Json.str s!"No command found at line {lineNo}{hint}")])
        return Json.mkObj [("forked", Json.bool false), ("done", Json.bool true)]
    stMut := { stMut with target? := some target }
    stateRef.set stMut
    let place := Place.ofJson reqJson lineNo
    let cpid ← runChild respPath timeoutMs do
      if op == "goals" then
        runGoalsChild target place respPath
      else if op == "try" then
        runTryChild target place (str "tactic") respPath
      else
        let tacs := match reqJson.getObjVal? "tactics" with
          | .ok (.arr xs) => xs.filterMap fun x => (x.getStr?).toOption
          | _ => #[]
        let perMs := (reqJson.getObjValAs? Nat "tactic_timeout_ms").toOption.getD 10000
        let stopOnProved := (reqJson.getObjValAs? Bool "stop_on_proved").toOption.getD true
        let maxPar := (reqJson.getObjValAs? Nat "max_parallel").toOption.getD 4
        let stream := (reqJson.getObjValAs? Bool "stream").toOption.getD false
        runTryManyChild target place tacs perMs stopOnProved maxPar respPath stream
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid ([("target_cached", Json.bool targetHit)] ++ counts)
  | "lookup", _ =>
    stateRef.set stMut
    let pstateStart := (cps.back?.map (·.parserAfter)).getD hdrParser
    let cstateStart := (cps.back?.map (·.stateAfter)).getD fileBase
    let cpid ← runChild respPath timeoutMs <|
      runLookupInFileChild ictx pstateStart cstateStart (str "src") candidates? respPath
    if cpid == 0xffffffff then
      return forkFailedAck
    return childAck cpid counts
  | _, _ =>
    stateRef.set stMut
    return Json.mkObj [("forked", Json.bool false), ("error", Json.str s!"bad request op={op}")]

def mergeAckMeta (data ack : Json) (wallMs : Float) : Json := Id.run do
  let .ok obj := data.getObj? | return data
  let mut fields := obj.toArray.toList.filter (·.1 != "wall_ms")
  fields := fields ++ [("wall_ms", toJson wallMs)]
  for k in ["cached_cmds", "added_cmds", "reused_cmds", "target_cached", "sync_ms"] do
    if let .ok v := ack.getObjVal? k then
      fields := (fields.filter (·.1 != k)) ++ [(k, v)]
  return Json.mkObj fields

def envHeaderConfig : IO HeaderConfig := do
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
  let fullImports := (← IO.getEnv "LEANBOOST_FULL_IMPORTS") == some "1"
  return { headerSrc, initFileName, mainModName, pkgId?, rawOpts, fullImports }

unsafe def serveSocket (listenFd : UInt32) (listenInfo : Json) : IO Unit := do
  let defer := (← IO.getEnv "LEANBOOST_DEFER_HEADER") == some "1"
  -- Refs, not `let mut`: `do` drops `let mut` changes made inside a `try` that throws, and each connection
  -- runs inside one, so a connection error used to forget the session (and a pending quit).
  let sessRef ← IO.mkRef (none : Option ReadySession)
  if !defer then
    let s ← initSession (← envHeaderConfig)
    IO.println s!"READY {s.readyJson.compress}"
    (← IO.getStdout).flush
    sessRef.set (some s)
  else
    IO.println s!"LISTENING {listenInfo.compress}"
    (← IO.getStdout).flush

  let pid ← IO.Process.getPID
  let tmpBase := (← IO.getEnv "TMPDIR").getD "/tmp"
  let nextId ← IO.mkRef 1
  let stateRef ← IO.mkRef ({} : SessionMut)
  let reqSeqRef ← IO.mkRef (0 : Nat)
  let quitRef ← IO.mkRef false

  while !(← quitRef.get) do
    let cfd? ← try
      let fd ← leanboostSockAccept listenFd
      pure (some fd)
    catch ex =>
      IO.eprintln s!"serveSocket accept error: {ex}"
      IO.sleep 20
      pure none
    let some cfd := cfd? | continue
    try
      let mut connOpen := true
      while connOpen && !(← quitRef.get) do
        let msg ← try leanboostFdReadMsg cfd catch _ => pure ""
        if msg.isEmpty then
          connOpen := false
        else
          match Json.parse msg with
          | .error e =>
            leanboostFdWriteMsg cfd (Json.mkObj [("ok", Json.bool false), ("error", Json.str e)]).compress
          | .ok reqJson =>
            let str (k : String) (dflt : String := "") : String := (reqJson.getObjValAs? String k).toOption.getD dflt
            let op := str "op"
            if op == "ping" then
              let stateStr := if (← sessRef.get).isSome then "ready" else "preimport"
              leanboostFdWriteMsg cfd (Json.mkObj [
                ("ok", Json.bool true), ("state", Json.str stateStr), ("pid", toJson pid.toNat)]).compress
            else if op == "quit" then
              leanboostFdWriteMsg cfd (Json.mkObj [("ok", Json.bool true), ("bye", Json.bool true)]).compress
              quitRef.set true
            else if op == "upload_bundle" then
              if (← sessRef.get).isSome then
                leanboostFdWriteMsg cfd (Json.mkObj [
                  ("ok", Json.bool false), ("error", Json.str "upload_bundle is only allowed before init_header")]).compress
                connOpen := false
              else
                let count := ((reqJson.getObjValAs? Nat "count").toOption.getD 0).toUInt32
                let allowedDir? ← IO.getEnv "LEANBOOST_BUNDLE_DIR"
                let reqDest := str "dest_dir" "/mnt/project/lib/lean"
                let destDir := match allowedDir? with
                  | some d => if !d.isEmpty then d else reqDest
                  | none => reqDest
                try
                  let written ← leanboostRecvBundle cfd count destDir
                  leanboostFdWriteMsg cfd (Json.mkObj [
                    ("ok", Json.bool true), ("written_bytes", toJson written.toNat)]).compress
                catch ex =>
                  leanboostFdWriteMsg cfd (Json.mkObj [
                    ("ok", Json.bool false), ("error", Json.str ex.toString)]).compress
                  connOpen := false
            else if op == "init_header" then
              if (← sessRef.get).isSome then
                leanboostFdWriteMsg cfd (Json.mkObj [
                  ("ok", Json.bool false), ("error", Json.str "header already initialized")]).compress
              else
                try
                  if let .ok lpArr := reqJson.getObjValAs? (Array String) "lean_path" then
                    let sysLib := (← findSysroot) / "lib" / "lean"
                    Lean.searchPathRef.set ((lpArr.map System.FilePath.mk).toList ++ [sysLib])
                  let rawOpts := match reqJson.getObjVal? "lean_options" with
                    | .ok j => rawOptionsFromJson j
                    | .error _ => {}
                  let pkgStr := str "package_name"
                  let cfg : HeaderConfig := {
                    headerSrc := str "header_src"
                    initFileName := str "file_name" "<header>"
                    mainModName := (str "module_name").toName
                    pkgId? := if pkgStr.isEmpty then none else some pkgStr
                    rawOpts
                    fullImports := (reqJson.getObjValAs? Bool "full_imports").toOption.getD false
                  }
                  let s ← initSession cfg
                  sessRef.set (some s)
                  leanboostFdWriteMsg cfd s.readyJson.compress
                catch ex =>
                  leanboostFdWriteMsg cfd (Json.mkObj [
                    ("ok", Json.bool false), ("error", Json.str ex.toString)]).compress
            else
              match ← sessRef.get with
              | none =>
                leanboostFdWriteMsg cfd (Json.mkObj [
                  ("ok", Json.bool false), ("error", Json.str "worker is in preimport state; call init_header first")]).compress
              | some sess =>
                let reqSeq ← reqSeqRef.modifyGet fun n => (n + 1, n + 1)
                let respPath := System.FilePath.mk s!"{tmpBase}/leanboost_sresp_{pid}_{reqSeq}.json"
                let t0 ← IO.monoNanosNow
                let ack ← dispatchRequest sess stateRef nextId reqJson respPath
                let forked := (ack.getObjValAs? Bool "forked").toOption.getD false
                if !forked then
                  let t1 ← IO.monoNanosNow
                  let wallMs := (t1 - t0).toFloat / 1000000.0
                  let out ← if (ack.getObjValAs? Bool "header_changed").toOption.getD false then
                    pure (Json.mkObj [("ok", Json.bool false), ("header_changed", Json.bool true)])
                  else if ← respPath.pathExists then
                    let txt ← IO.FS.readFile respPath
                    try IO.FS.removeFile respPath catch _ => pure ()
                    match Json.parse txt with
                    | .ok j => pure (mergeAckMeta j ack wallMs)
                    | .error e => pure (Json.mkObj [("ok", Json.bool false), ("error", Json.str e)])
                  else
                    let err := (ack.getObjValAs? String "error").toOption.getD "request rejected"
                    pure (Json.mkObj [("ok", Json.bool false), ("error", Json.str err)])
                  leanboostFdWriteMsg cfd out.compress
                  if (ack.getObjValAs? Bool "done").toOption == some true then
                    let readyCheck : IO Bool := do
                      return (← leanboostFdReady cfd) || (← leanboostFdReady listenFd)
                    let st : UInt32 := if (ack.getObjValAs? Bool "timed_out").toOption == some true then 1 else 0
                    postWaitMaintenance stateRef nextId 0 st readyCheck
                else
                  let cpid := ((ack.getObjValAs? Nat "pid").toOption.getD 0).toUInt32
                  let timeoutSec : Float := (reqJson.getObjValAs? Float "timeout").toOption.getD
                    (((reqJson.getObjValAs? Nat "timeout").toOption.map Nat.toFloat).getD 60.0)
                  let rawMs := (timeoutSec * 1000.0).toUInt64.toNat
                  let clampedMs : UInt32 := (max 50 (min 3600000 rawMs)).toUInt32
                  let waitRaw ← leanboostWaitpidTimeout cpid clampedMs
                  let timedOut := (waitRaw &&& 0x80000000) != 0
                  let waitStatus := waitRaw &&& 0x7fffffff
                  let t1 ← IO.monoNanosNow
                  let wallMs := (t1 - t0).toFloat / 1000000.0
                  let existsResp ← respPath.pathExists
                  let out ← if timedOut then
                    if existsResp then try IO.FS.removeFile respPath catch _ => pure ()
                    pure (Json.mkObj [
                      ("ok", Json.bool false), ("status", Json.str "timeout"),
                      ("error", Json.str s!"Timed out after {timeoutSec}s"), ("wall_ms", toJson wallMs)])
                  else if existsResp then
                    let txt ← IO.FS.readFile respPath
                    try IO.FS.removeFile respPath catch _ => pure ()
                    match Json.parse txt with
                    | .ok j => pure (mergeAckMeta j ack wallMs)
                    | .error e => pure (Json.mkObj [("ok", Json.bool false), ("status", Json.str "crash"), ("error", Json.str e)])
                  else
                    pure (Json.mkObj [
                      ("ok", Json.bool false), ("status", Json.str "crash"),
                      ("error", Json.str s!"Worker child exited without response (wait={waitStatus})"),
                      ("wall_ms", toJson wallMs)])
                  leanboostFdWriteMsg cfd out.compress
                  if !timedOut then
                    let readyCheck : IO Bool := do
                      return (← leanboostFdReady cfd) || (← leanboostFdReady listenFd)
                    postWaitMaintenance stateRef nextId cpid waitStatus readyCheck
    catch ex =>
      IO.eprintln s!"serveSocket connection error: {ex}"
      -- A forked child that throws must exit, not fall back into this loop as a second server.
      if (← IO.Process.getPID) != pid then
        leanboostExitNow 1
    finally
      try leanboostFdClose cfd catch _ => pure ()
      leanboostReapAny
  try leanboostFdClose listenFd catch _ => pure ()

end LeanBoostSession

open LeanBoostSession

unsafe def main (_ : List String) : IO Unit := do
  if (← IO.getEnv "LEANBOOST_PARENT_DEATHSIG") == some "1" then
    leanboostSetPdeathsig
  initSearchPath (← findSysroot)
  enableInitializersExecution

  if let some vsockStr ← IO.getEnv "LEANBOOST_VSOCK_PORT" then
    if !vsockStr.isEmpty then
      let port := vsockStr.trimAscii.toString.toNat!.toUInt32
      let fd ← leanboostVsockListen port
      serveSocket fd (Json.mkObj [("vsock_port", toJson port.toNat)])
      return
  if let some unixPath ← IO.getEnv "LEANBOOST_UNIX_SOCK" then
    if !unixPath.isEmpty then
      let fd ← leanboostUnixListen unixPath
      serveSocket fd (Json.mkObj [("unix_sock", Json.str unixPath)])
      return

  let sess ← initSession (← envHeaderConfig)
  IO.println s!"READY {sess.readyJson.compress}"
  (← IO.getStdout).flush

  let nextId ← IO.mkRef 1
  let stateRef ← IO.mkRef ({} : SessionMut)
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
      postWaitMaintenance stateRef nextId cpid st leanboostStdinReady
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
    let respPath := System.FilePath.mk (str "resp_path")
    let ack ← dispatchRequest sess stateRef nextId reqJson respPath
    reply ack
    -- A request that ran here (no-fork mode) left its tail job now, as a forked one does at its WAIT.
    if (ack.getObjValAs? Bool "done").toOption == some true then
      let st : UInt32 := if (ack.getObjValAs? Bool "timed_out").toOption == some true then 1 else 0
      postWaitMaintenance stateRef nextId 0 st leanboostStdinReady
