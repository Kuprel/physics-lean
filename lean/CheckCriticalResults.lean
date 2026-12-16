import FromAxioms.TwoQubitPPT
import FromAxioms.SchmidtProtocol
import FromAxioms.SpinCHSH
import FromAxioms.PointerDilation
import FromAxioms.OrbitalFilling
import FromAxioms.CoulombStability
import FromAxioms.HartreeFock
import FromAxioms.GrandCanonical
import FromAxioms.TimelikeFocusing

/-! Inspect the axioms used by the Critical Path results. -/
#print axioms FromAxioms.WernerPair.separable_ppt
#print axioms FromAxioms.WernerPair.separable_iff
#print axioms FromAxioms.WernerPair.ppt_iff_separable
#print axioms FromAxioms.PPT.iff_separable
#print axioms FromAxioms.SchmidtProtocol.nielsen
#print axioms FromAxioms.SchmidtProtocol.two_level
#print axioms FromAxioms.SpinCHSH.sharp
#print axioms FromAxioms.SpinCHSH.maximum
#print axioms FromAxioms.SpinCHSH.no_violation
#print axioms FromAxioms.PointerDilation.instrument
#print axioms FromAxioms.PointerDilation.naimark
#print axioms FromAxioms.OrbitalFilling.multiplicity
#print axioms FromAxioms.OrbitalFilling.expectation
#print axioms FromAxioms.OrbitalFilling.ground
#print axioms FromAxioms.CoulombStability.stability
#print axioms FromAxioms.SlaterEnergy.direct_exchange
#print axioms FromAxioms.SlaterEnergy.hartree_fock
#print axioms FromAxioms.SlaterEnergy.equations
#print axioms FromAxioms.GrandCanonical.ground_mode
#print axioms FromAxioms.GrandCanonical.boson
#print axioms FromAxioms.GrandCanonical.fermion
#print axioms FromAxioms.TimelikeFocusing.focal_point
