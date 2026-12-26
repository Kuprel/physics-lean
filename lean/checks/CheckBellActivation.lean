import math.BellActivation
import math.AxiomScan

/-! Check every proof supporting the mixed-state U9 results. -/

#print axioms Theory.BellSigns.manyCopyNonlocality_of_gain
#print axioms Theory.BellSigns.manyCopyNonlocality_of_score
#print axioms Theory.BellSigns.manyCopyNonlocality_of_distillable
#print axioms Theory.BellSigns.manyCopyNonlocality_two_qubit
#print axioms Theory.BellSigns.manyCopyNonlocality_qubit_npt
#print axioms Theory.BellSigns.manyCopyNonlocality_ppt_qutrit
#print axioms Theory.BellSigns.manyCopyNonlocality_iff_full_rank
#print axioms Theory.BellSigns.delayed_nonlocality
#print axioms Theory.BellSigns.ppt_no_uniform_copy_bound

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let axiomsOf ← Theory.axiomScan env
  let mut nDecls : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`physics).isPrefixOf mod.module || (`problems).isPrefixOf mod.module then
      throwError "Unexpected import {mod.module}"
    unless #[`math.BellSignBounds, `math.BellRealignment, `math.BellCompression,
      `math.BellDistillation, `math.BellStateGeometry, `math.BellLocalTables, `math.BellErasure,
      `math.BellErasurePowers, `math.BellManyCopies, `math.BellActivation].contains mod.module do
      continue
    for name in data.constNames, decl in data.constants do
      if let .axiomInfo _ := decl then throwError "New axiom {name}"
      for ax in ← axiomsOf name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      nDecls := nDecls + 1
  if nDecls == 0 then throwError "Missing U9 proofs"
  logInfo m!"Audited {nDecls} Bell declarations"
