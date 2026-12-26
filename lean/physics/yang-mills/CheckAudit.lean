import CheckSlide
import CheckWallGradient
import CheckFluxDrop
import CheckOddProjection
import CheckWalkLimit
import CheckVolumeCost
import CheckPlaneCover
import CheckCuts
import CheckPanels
import math.AxiomScan

/-! Audit every declaration in the local Wilson checks, including private
proofs. The public interface must contain no proof of the desired gap. -/
open Lean Elab Command

private def physicalName (n : Name) : Bool :=
  let n := privateToUserName n
  (`Theory.Axioms).isPrefixOf n || (`Theory.ExperimentalConditions).isPrefixOf n

run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    let m := mod.module
    if (`physics).isPrefixOf m || (`problems).isPrefixOf m || (`checks).isPrefixOf m ||
        (`Comparators).isPrefixOf m then
      throwError "Unexpected import {m}"
    unless m.toString.startsWith "Check" ||
        m == `YangMills.PerturbativeMatching do continue
    modules := modules + 1
    for n in data.constNames, ci in data.constants do
      if ci.isAxiom then throwError "New axiom {n} in {m}"
      if physicalName n then throwError "Physical premise {n} in {m}"
      for d in ci.getUsedConstantsAsSet do
        if physicalName d then throwError "Physical premise {d} referenced by {n} in {m}"
      for a in ← axiomsOf n do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "Unexpected axiom {a} in {n} from {m}"
      decls := decls + 1
      if ci.isTheorem then proofs := proofs + 1
  if proofs == 0 then throwError "Missing Wilson proofs"
  logInfo m!"Audited {modules} modules, {decls} declarations, {proofs} proofs."
