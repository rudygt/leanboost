import Lean
import NormScan
/-! Export public proof bodies from trusted built modules as a postorder DAG.
The wire format also accepts the existing graph experiments' M/N/T shards. -/
open Lean
namespace ProofGraph

-- Per-module ids are discarded after the load. Never keep pointers into unmapped Lean regions.
structure Store where
  ids : Std.HashMap ExprStructEq Nat := {}
abbrev Emit := StateT Store IO

def clean (s : String) : String :=
  ((s.replace "%" "%25").replace "\t" "%09").replace "\n" "%0A" |>.replace "\r" "%0D"

partial def visit (out : IO.FS.Handle) (expr : Expr) : Emit Nat := do
  let e := expr.consumeMData
  if let some id := (← get).ids[ExprStructEq.mk e]? then return id
  let (k, label, children) : String × String × Array Expr := match e with
    | .app f a => ("app", "", #[f,a])
    | .lam _ ty b _ => ("lam", "", #[ty,b])
    | .forallE _ ty b _ => ("forall", "", #[ty,b])
    | .letE _ ty val b _ => ("let", "", #[ty,val,b])
    | .proj n i b => ("proj", s!"{n}.{i}", #[b])
    | .const n _ => ("const", s!"{n}", #[])
    | .bvar i => ("bvar", toString i, #[])
    | .lit l => ("lit", reprStr l, #[])
    | .sort u => ("sort", toString u, #[])
    | .fvar v => ("fvar", toString v.name, #[])
    | .mvar v => ("mvar", toString v.name, #[])
    | .mdata _ b => ("metadata", "", #[b])
  let childIds ← children.mapM (visit out)
  let id := (← get).ids.size
  let levels := match e with
    | .const _ us => String.intercalate "," (us.map toString)
    | _ => ""
  let row := String.intercalate "\t" <|
    ["N",toString id,k,clean label,clean levels,toString e.looseBVarRange] ++ childIds.toList.map toString
  out.putStrLn row
  modify fun s => {s with ids := s.ids.insert (ExprStructEq.mk e) id}
  return id

def exportParts (out : IO.FS.Handle) (parts : Array (ModuleData × CompactedRegion)) : Emit Unit := do
  let mut priv : Std.HashMap Name ConstantInfo := {}
  if let some (p,_) := parts[2]? then
    for c in p.constants do priv := priv.insert c.name c
  let some (pub, _) := parts[0]? | return
  for c in pub.constants do
    if NormScan.classifyDecl c.name != "user" then continue
    let real := priv.getD c.name c
    let .thmInfo tv := real | continue
    let a ← visit out tv.type
    let b ← visit out tv.value
    out.putStrLn s!"T\t{clean c.name.toString}\t{a}\t{b}"

end ProofGraph

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let out ← IO.FS.Handle.mk ⟨args[1]!⟩ .write
  for line in (← IO.FS.readFile ⟨args[0]!⟩).splitOn "\n" do
    if line.isEmpty then continue
    let cols := line.splitOn "\t"
    unless cols.length == 5 do throw <| IO.userError "bad module manifest"
    let paths := (cols.drop 2).filter (· != "") |>.map System.FilePath.mk
    let parts ← readModuleDataParts paths.toArray
    let rs := parts.map (·.2)
    out.putStrLn s!"M\t{cols[0]!}"
    let _ ← (ProofGraph.exportParts out parts).run {}
    out.flush
    for r in rs do r.free
