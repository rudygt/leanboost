import Lean
import NormScan
import AlgebraValue

/-! Stream-scan built `.olean` files without importing them: one row per theorem with its
`NormStmtExpr` key (`NormScan.lean`), the same key a session computes for a statement. -/

open Lean

namespace LeanBoostScan

/-- Writes a row for every theorem of one module (from its `.olean` parts) and a stats row; returns how
many theorems, or `none` when the module has no data. Rows are fresh strings, so once this returns
nothing refers into the module's compacted regions. -/
unsafe def scanModule (modName pkgName : String) (partsArr : Array (ModuleData × CompactedRegion))
    (thmsHandle statsHandle : IO.FS.Handle) : IO (Option Nat) := do
  let some (mpub, _) := partsArr[0]?
    | return none
  let mpriv? := partsArr[2]?.map (·.1)
  let mut thmCount : Nat := 0

  let mut pubMap : Std.HashMap Name ConstantInfo := {}
  for c in mpub.constants do
    pubMap := pubMap.insert c.name c
  let mut privMap : Std.HashMap Name ConstantInfo := {}
  if let some mpriv := mpriv? then
    for c in mpriv.constants do
      privMap := privMap.insert c.name c

  let mut hState : NormScan.HashState := {}
  let mut nThmUserExp : Nat := 0
  let mut nThmPrivExp : Nat := 0
  let mut nThmAuxExp : Nat := 0
  let mut nThmUserOnlyPriv : Nat := 0
  let mut nThmPrivOnlyPriv : Nat := 0
  let mut nThmAuxOnlyPriv : Nat := 0
  let mut nDefExp : Nat := 0
  let mut nDefHidden : Nat := 0
  let mut nInd : Nat := 0
  let mut nCtor : Nat := 0
  let mut nRec : Nat := 0
  let mut nAxiomTrue : Nat := 0
  let mut nOpaque : Nat := 0
  let mut nQuot : Nat := 0

  let cache ← IO.mkRef ({} : AlgebraKey.State)
  let processThm (exported : Bool) (cName : Name) (lvls : List Name) (ty : Expr) (hs : NormScan.HashState) :
      BaseIO (String × String × NormScan.HashState) := do
    let kind := NormScan.classifyDecl cName
    let (lvlMap, canonLvls) := NormScan.mkLevelMap lvls
    let (normE, _) := (NormScan.normExprGo lvlMap ty).run ({}, {})
    let (normH, hsNext) := (NormScan.hashDeclType canonLvls normE).run hs
    let expFlag := if exported then "1" else "0"
    -- Nothing for an identity: `ring` proves it, and all those with the same variables would have one key.
    let algebra ← if kind == "aux" then pure "" else do match ← AlgebraKey.ofTheorem ty cache with
      | some s => pure (if s.identity then "" else toString s.stored)
      | none => pure ""
    let general ← if algebra.isEmpty then pure "" else do match ← AlgebraKey.ofGeneral ty cache with
      | some s => pure (if s.identity then "" else toString s.stored)
      | none => pure ""
    let row := s!"{cName}\t{modName}\t{pkgName}\t{kind}\t{expFlag}\t{normH}\t{algebra}\t{general}\n"
    return (kind, row, hsNext)

  -- 1. Exported constants from pub.olean
  for cinfo in mpub.constants do
    match cinfo with
    | .thmInfo tv =>
      let (kind, row, hsNext) ← processThm true cinfo.name tv.levelParams tv.type hState
      hState := hsNext
      thmCount := thmCount + 1
      match kind with
      | "user" => nThmUserExp := nThmUserExp + 1
      | "priv" => nThmPrivExp := nThmPrivExp + 1
      | _ => nThmAuxExp := nThmAuxExp + 1
      thmsHandle.putStr row
    | .axiomInfo _ =>
      match privMap[cinfo.name]? with
      | some (.thmInfo tv) =>
        let (kind, row, hsNext) ← processThm true cinfo.name tv.levelParams tv.type hState
        hState := hsNext
        thmCount := thmCount + 1
        match kind with
        | "user" => nThmUserExp := nThmUserExp + 1
        | "priv" => nThmPrivExp := nThmPrivExp + 1
        | _ => nThmAuxExp := nThmAuxExp + 1
        thmsHandle.putStr row
      | some (.defnInfo _) => nDefHidden := nDefHidden + 1
      | some (.opaqueInfo _) => nOpaque := nOpaque + 1
      | _ => nAxiomTrue := nAxiomTrue + 1
    | .defnInfo _ => nDefExp := nDefExp + 1
    | .inductInfo _ => nInd := nInd + 1
    | .ctorInfo _ => nCtor := nCtor + 1
    | .recInfo _ => nRec := nRec + 1
    | .opaqueInfo _ => nOpaque := nOpaque + 1
    | .quotInfo _ => nQuot := nQuot + 1

  -- 2. Private-only theorems from priv.olean.private
  if let some mpriv := mpriv? then
    for cinfo in mpriv.constants do
      if !pubMap.contains cinfo.name then
        if let .thmInfo tv := cinfo then
          let (kind, row, hsNext) ← processThm false cinfo.name tv.levelParams tv.type hState
          hState := hsNext
          thmCount := thmCount + 1
          match kind with
          | "user" => nThmUserOnlyPriv := nThmUserOnlyPriv + 1
          | "priv" => nThmPrivOnlyPriv := nThmPrivOnlyPriv + 1
          | _ => nThmAuxOnlyPriv := nThmAuxOnlyPriv + 1
          thmsHandle.putStr row

  let isMod := if mpub.isModule then "1" else "0"
  let privSize := match mpriv? with | some mp => mp.constants.size | none => 0
  let statRow := s!"{modName}\t{pkgName}\t{isMod}\t{mpub.imports.size}\t{mpub.constants.size}\t{privSize}\t{nThmUserExp}\t{nThmPrivExp}\t{nThmAuxExp}\t{nThmUserOnlyPriv}\t{nThmPrivOnlyPriv}\t{nThmAuxOnlyPriv}\t{nDefExp}\t{nDefHidden}\t{nInd}\t{nCtor}\t{nRec}\t{nAxiomTrue}\t{nOpaque}\t{nQuot}\n"
  statsHandle.putStr statRow
  return some thmCount

unsafe def streamScan (manifestPath thmsOutPath statsOutPath : System.FilePath) : IO Unit := do
  let t0 ← IO.monoNanosNow
  let rawManifest ← IO.FS.readFile manifestPath
  let thmsHandle ← IO.FS.Handle.mk thmsOutPath .write
  let statsHandle ← IO.FS.Handle.mk statsOutPath .write

  let mut modCount : Nat := 0
  let mut thmCount : Nat := 0
  let mut errCount : Nat := 0

  for line in rawManifest.splitOn "\n" do
    let trimmed := line.replace "\r" ""
    if trimmed.isEmpty then
      continue
    let parts := trimmed.splitOn "\t"
    if parts.length < 5 then
      continue
    let modName := parts[0]!
    let pkgName := parts[1]!
    let pubPath : System.FilePath := ⟨parts[2]!⟩
    let srvPath : System.FilePath := ⟨parts[3]!⟩
    let prvPath : System.FilePath := ⟨parts[4]!⟩

    let readRes ← try
      -- A file without `module` builds one `.olean`; a module-system file also builds `.server` and `.private`.
      let paths := if srvPath.toString.isEmpty then #[pubPath] else #[pubPath, srvPath, prvPath]
      let arr ← readModuleDataParts paths
      pure (Except.ok arr)
    catch e =>
      pure (Except.error (toString e))

    match readRes with
    | .error err =>
      errCount := errCount + 1
      IO.eprintln s!"warn: failed reading {modName} ({pubPath}): {err}"
    | .ok partsArr =>
      let regions := partsArr.map (·.2)
      match ← scanModule modName pkgName partsArr thmsHandle statsHandle with
      | some n =>
        modCount := modCount + 1
        thmCount := thmCount + n
      | none => errCount := errCount + 1
      -- Nothing read from the module is alive any more: unmap its files, or they add up to gigabytes.
      for r in regions do
        r.free

  thmsHandle.flush
  statsHandle.flush
  let t1 ← IO.monoNanosNow
  IO.eprintln s!"stream-scan: modules={modCount} thms={thmCount} errors={errCount} elapsed_ms={(t1 - t0) / 1000000}"

end LeanBoostScan

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  match args with
  | ["stream-scan", manifest, thmsOut, statsOut] =>
    LeanBoostScan.streamScan ⟨manifest⟩ ⟨thmsOut⟩ ⟨statsOut⟩
  | _ =>
    throw <| IO.userError "usage: leanboost-scan stream-scan <manifest.tsv> <thms.tsv> <stats.tsv>"
