import Mathlib
import math.Irreducible

/-!
# Independent numerical inputs

These real numbers are the inputs used in specific calculations. Choosing
a decimal here does not establish an exact value in nature. In particular
the reported standard uncertainty is not a deterministic error bound.

C1–C3 are [SI defining values](https://www.bipm.org/en/measurement-units/si-defining-constants).
C4–C6 use the [2022 CODATA tables](https://physics.nist.gov/cuu/Constants/Table/allascii.txt).
C7–C9 record the inputs of the existing worked examples. Derived
quantities belong with their applications. See Scales, Charges and PlanckResponse.
-/
namespace Theory
noncomputable section

-- C1 SI definition, speed of light in vacuum in m/s
def Scales.c_SI : ℝ := 299792458

-- C2 SI definition, Planck constant in J s
def QEDCoulomb.planckSI : ℝ := 6.62607015e-34

-- C3 SI definition, elementary charge in C
def QEDCoulomb.chargeSI : ℝ := 1.602176634e-19

-- C4 Measured input, central value of the gravitational constant in m³/(kg s²)
def Scales.G_SI : ℝ := 6.67430e-11

-- C5 Adjusted input, central vacuum permittivity in F/m
def QEDCoulomb.permittivitySI : ℝ := 8.8541878188e-12

-- C6 Reported standard uncertainty in C5, in F/m
def QEDCoulomb.permittivityUncertainty : ℝ := 1.4e-21

-- C7 Rounded input for the hydrogen example in kg
def Charges.hydrogenMassSI : ℝ := 1.6735e-27

-- C8 Example setting, collision energy in GeV
def Scales.colliderGeV : ℝ := 13600

-- C9 Example setting, horizon radius in m
def Edge.radiusSI : ℝ := 1.7e26

end
end Theory
