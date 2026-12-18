import math.PhotonMasses

/-!
# A coherent sum of the one- and two-photon vectors

Odd Gaussian moments cancel the cross terms even after translation.
Consequently the scalar momentum and invariant-mass measures add,
without a statistical mixing prescription.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open MeasureTheory WightmanDomain JointMomentum IsolatedMass TranslationAlgebra
  ConnectedSpectrum
open scoped InnerProductSpace ComplexConjugate

theorem single_mass (f : realTests) :
    massLaw (single f) = law evolution (single f) Set.univ • Measure.dirac 0 :=
  (Measure.map_congr (g := fun _ => (0 : ℝ)) (mass_zero f)).trans (Measure.map_const _ _)

def pulseState (f : realTests) := single f + pair f

theorem pulse_orthogonal (f : realTests) : ⟪ground,pulseState f⟫_ℂ = 0 := by
  rw [pulseState,inner_add_right,single_orthogonal,pair_orthogonal,zero_add]

theorem pulse_law (f : realTests) :
    law evolution (pulseState f) = law evolution (single f) + law evolution (pair f) :=
  GaussianParticles.mixed ψ translation word_continuous f f

theorem pulse_mass (f : realTests) :
    massLaw (pulseState f) = massLaw (single f) + massLaw (pair f) := by
  unfold massLaw masses
  rw [pulse_law,Measure.map_add _ _ IsolatedMass.measurable]

theorem mass_atom (f : realTests) (s : ℝ) : (massLaw (pulseState f)).real {s} =
    if s = 0 then ‖single f‖^2 else 0 := by
  have m : (law evolution (single f)).real Set.univ = ‖single f‖^2 :=
    (data evolution).mass _
  rw [Measure.real,pulse_mass,Measure.add_apply,pair_atomless,add_zero,single_mass,
    Measure.smul_apply,Measure.dirac_apply' _ (measurableSet_singleton _)]
  by_cases h : s = 0
  · simpa [h,Measure.real] using m
  · simp [h,Ne.symm h]

end
end Theory.MaxwellReadings.Radiation
