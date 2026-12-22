import Lean

set_option autoImplicit false

/-!
# Unused arguments on registered theorems

Read proof terms directly from the built modules. Count parameters in
the types of used arguments, including transitive dependencies. Passing
a hypothesis to a helper that discards it still calls for review.
-/
open Lean

namespace CheckResultArguments

/-- Peel off the complete initial binder list before testing occurrences.
A point-free tail already supplies the remaining function as a whole. -/
private partial def unused (body : Expr) (args : Array (Name × BinderInfo × Expr) := #[]) :
    Array Name :=
  match body with
  | .mdata _ e => unused e args
  | .lam n ty e bi => unused e (args.push (n,bi,ty))
  | e => Id.run do
    let mut names := #[]
    let mut live := #[(args.size, e)]
    for (n,bi,ty) in args.reverse, j in [:args.size] do
      let i := args.size - j - 1
      if live.any (fun (depth, term) => term.hasLooseBVar (depth - i - 1)) then
        live := live.push (i, ty)
      else if bi.isExplicit && !n.isAnonymous then
        names := names.push n
    return names.reverse

def check (root : System.FilePath) (table : System.FilePath) : IO Unit := do
  let mut errors := 0
  let mut checked := 0
  let mut missing := 0
  for line in ← IO.FS.lines table do
    unless line.startsWith "M" || line.startsWith "P" || line.startsWith "U" do continue
    let [tag, name, file, _] := line.splitOn "\t"
      | throw (IO.userError s!"Malformed registry row {line}")
    if file == "math/UnsolvedTargets.lean" || file == "physics/UnsolvedTargets.lean" then continue
    let path := (root / file).withExtension "olean"
    unless ← path.pathExists do
      IO.eprintln s!"{tag} missing module {path}"
      missing := missing + 1
      continue
    let (data, _) ← readModuleData path
    let some (.thmInfo info) := data.constants.find? (·.name == name.toName)
      | do
        IO.eprintln s!"{tag} missing theorem {name} in {path}"
        missing := missing + 1
        continue
    let names := unused info.value
    unless names.isEmpty do
      IO.eprintln s!"{tag} {name} ignores {names}"
      errors := errors + 1
    checked := checked + 1
  if checked == 0 then throw (IO.userError "No registered theorems found")
  IO.println s!"Checked {checked} registered proof terms, {errors} with unused arguments"
  unless missing == 0 do throw (IO.userError s!"Missing {missing} registered proofs")
  unless errors == 0 do throw (IO.userError "Unused arguments in registered proofs")

end CheckResultArguments

def main (args : List String) : IO Unit := do
  match args with
  | [] => CheckResultArguments.check ".lake/build/lib/lean" "results.tsv"
  | [root, table] => CheckResultArguments.check root table
  | _ => throw (IO.userError "Expected either no arguments or an object directory and registry")
