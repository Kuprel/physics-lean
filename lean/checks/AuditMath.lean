import math.All

/-!
# Verify the mathematical foundation in isolation

Run `lake env lean checks/AuditMath.lean` from the Lean project after
building `math`. Importing every mathematical module in isolation checks
the entire import closure, even for assumptions which would be invisible
to `#print axioms`. Inspect the logical axioms of definitions, structure
fields, proofs and generated declarations as well.
-/
open Lean Elab Command

private def physicalName (n : Name) : Bool :=
  let n := privateToUserName n
  (`Theory.Axioms).isPrefixOf n || (`Theory.ExperimentalConditions).isPrefixOf n

-- Section parameters occur as binders in the compiled type. Check private
-- definitions too, while skipping Lean's internal auxiliary declarations.
private def fixedScalar (ci : ConstantInfo) : Bool := Id.run do
  if ci.isTheorem || ci.type.isForall || (privateToUserName ci.name).isInternal then
    return false
  let some ty := ci.type.getAppFn.constName? | return false
  return #[`Nat, `Int, `Rat, `Real, `Complex, `NNReal, `ENNReal, `EReal,
    `ENat, `NNRat, `Float].contains ty

run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let allowed : Array (String × Name) := #[
    ("L1", ``propext),
    ("L2", ``Classical.choice),
    ("L3", ``Quot.sound)]
  let mut modules : NameSet := {}
  let mut checked : Nat := 0
  let mut proofs : Nat := 0
  let mut used : NameSet := {}
  let mut seen : NameSet := {}
  for mod in env.header.modules, data in env.header.moduleData do
    let m := mod.module
    if (`physics).isPrefixOf m || (`problems).isPrefixOf m || (`checks).isPrefixOf m then
      throwError "math.All has a forbidden transitive import {m}"
    unless (`math).isPrefixOf m do continue
    modules := modules.insert m
    for n in data.constNames, ci in data.constants do
      if seen.contains n then continue
      seen := seen.insert n
      if ci.isAxiom then throwError "Axiom declared in {m} by {n}"
      if fixedScalar ci then
        throwError "Fixed numerical definition {n} in {m} belongs in physics"
      if physicalName n then
        throwError "Physical premise declared inside {m} by {n}"
      for d in ci.getUsedConstantsAsSet do
        if physicalName d then
          throwError "Physical premise {d} referenced by {n} in {m}"
      for a in ← axiomsOf n do
        unless allowed.any (fun entry => entry.2 == a) do
          throwError "Unexpected logical axiom {a} in {n} from {m}"
        used := used.insert a
      checked := checked + 1
      if ci.isTheorem then proofs := proofs + 1
  let mut files : Nat := 0
  for entry in ← System.FilePath.readDir "math" do
    -- math.All does not import nested folders, so this audit would miss them.
    if ← entry.path.isDir then throwError "Nested folder {entry.path} belongs in physics"
    if entry.path.extension != some "lean" then continue
    let some stem := entry.path.fileStem | throwError "Invalid math source path {entry.path}"
    let name := Name.str `math stem
    unless modules.contains name do throwError "Missing from math.All at {entry.path}"
    files := files + 1
  if files < 2 || proofs == 0 then throwError "No mathematical proofs were checked"
  logInfo m!"Checked {files-1} math modules and {checked} declarations including {proofs} proofs."
  for (tag, a) in allowed do
    unless (env.find? a).any (fun ci => ci.isAxiom) do
      throwError "Unexpected logical source {tag} {a}"
    if used.contains a then logInfo m!"{tag} {a}"
