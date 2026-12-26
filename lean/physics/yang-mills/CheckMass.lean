import CheckHamiltonian
import math.SpectralMass
import math.WilsonCheckFacts

/-!
# The Jaffe–Witten finite-mass condition
-/

set_option autoImplicit false

namespace WilsonPublicCheck
open Theory MeasureTheory Set Filter Topology
open scoped InnerProductSpace
noncomputable section
open YangMills

open SpectralMass

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem first_energy (a : T.Reconstructed) (m : FiniteMass (operatorEnergies T)) :
    IsLeast (operatorEnergies T ∩ Ioi 0) (sSup (widths (operatorEnergies T))) :=
  least_positive (by rw [generator_spectrum a]; exact energies_closed T) m.2.2.1 m.2.2.2.1

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.finite_mass_target
#print axioms WilsonPublicCheck.first_energy
