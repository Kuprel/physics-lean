import Lean

/-!
# Local proof dependencies

For each line of a tab-separated manifest (source file and matching Lean
object file), emit the source, internal name, displayed name, declaration
kind and direct constant references. For theorems a `|` field separates
these references from constants in the outer argument types. That lets
the reader distinguish inputs from conclusions and proof terms.
Include private and generated terms
so that following an intermediate helper does not lose a dependency.

Use this reader with the same Lean toolchain that compiled the objects.
The candidate index consumes these rows separately from the axiom checks.
-/
open Lean

-- Both named parameters and implications are forall binders in Lean.
private partial def inputNames : Expr → List Name
  | .forallE _ dom body _ => dom.getUsedConstants.toList ++ inputNames body
  | .mdata _ body => inputNames body
  | _ => []

private def inspectModule (out : IO.FS.Handle) (source path : String) : IO Unit := do
  let (data, _) ← readModuleData path
  for ci in data.constants do
    let role := if ci.isTheorem then "T" else if ci.isAxiom then "A" else "D"
    -- The type of a structure omits its fields. Its constructor includes them.
    -- Include every constructor so the same check works for inductive types.
    let used := ci.getUsedConstantsAsSet
    let ctors := match ci with
      | .inductInfo i => i.ctors.filter fun n => !used.contains n
      | _ => []
    let names := (ctors ++ used.toList).map Name.toString
    let parts := [source, ci.name.toString, (privateToUserName ci.name).toString, role]
    let inputs := if ci.isTheorem then
        "|" :: (inputNames ci.type).eraseDups.map Name.toString
      else []
    out.putStrLn (String.intercalate "\t" (parts ++ names ++ inputs))

def main (args : List String) : IO Unit := do
  let [manifest, output] := args
    | throw (IO.userError "Expected paths for the input manifest and output index")
  IO.FS.withFile output .write fun out => do
    for row in (← IO.FS.lines manifest) do
      let [source, path] := row.splitOn "\t"
        | throw (IO.userError s!"Malformed manifest entry {row}")
      inspectModule out source path
