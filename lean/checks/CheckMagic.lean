import problems.math.MagicStateSpectra

/-! The weight-distribution exclusions use only the mathematical foundation. -/

#print axioms Theory.HermitianCode.spectrum_law
#print axioms Theory.HermitianCode.Isotropic.entry_bound
#print axioms Theory.HermitianCode.Isotropic.triples_six
#print axioms Theory.HermitianCode.Isotropic.six_difference
#print axioms Theory.HermitianCode.Isotropic.overlap_estimate
#print axioms Theory.HermitianCode.triple_inequality
#print axioms Theory.HermitianCode.Candidates.appendix_exclusions

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut nDecls : Nat := 0
  for mod in env.header.modules, data in env.header.moduleData do
    if (`physics).isPrefixOf mod.module || (`problems.physics).isPrefixOf mod.module then
      throwError "Unexpected physical import {mod.module}"
    unless mod.module == `problems.math.MagicStateSpectra do continue
    for name in data.constNames, decl in data.constants do
      if let .axiomInfo _ := decl then throwError "New axiom {name}"
      for ax in ← collectAxioms name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "{name} depends on {ax}"
      nDecls := nDecls + 1
  if nDecls == 0 then throwError "Missing magic-state proofs"
  logInfo m!"Audited {nDecls} problem declarations"
