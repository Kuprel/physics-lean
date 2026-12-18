import CheckHamiltonian
import problems.math.UnsolvedTargets
import math.SpectralMass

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

/-- The mass is the finite positive supremum of the admissible gap widths.
Boundedness is explicit because the real supremum is a total function. -/
def FiniteMass (S : Set ℝ) : Prop :=
  0 ∈ S ∧ S ⊆ Ici 0 ∧ (widths S).Nonempty ∧ BddAbove (widths S) ∧ 0 < sSup (widths S)

theorem finite_mass_target {G : Type} (M : G → Type*) (spec : (g : G) → M g → Set ℝ) :
    UnsolvedTargets.massGap M spec ↔ ∀ g, ∃ T : M g, FiniteMass (spec g T) := by
  simp only [UnsolvedTargets.massGap,FiniteMass,finite_mass_iff]

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

theorem first_energy (a : T.Reconstructed) (m : FiniteMass (operatorEnergies T)) :
    IsLeast (operatorEnergies T ∩ Ioi 0) (sSup (widths (operatorEnergies T))) :=
  least_positive (by rw [generator_spectrum a]; exact energies_closed T) m.2.2.1 m.2.2.2.1

end
end WilsonPublicCheck

#print axioms WilsonPublicCheck.finite_mass_target
#print axioms WilsonPublicCheck.first_energy
