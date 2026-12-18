import math.LightReadings
import math.MaxwellReadings
import math.VectorReadings
import physics.Axioms

/-! # Electromagnetic measurements

These predicates describe the specified experiment. Each application
supplies the relevant hypotheses or proves them for its own data.
-/

section
namespace Theory
noncomputable section
open Axioms Matrix CoordinateChange Forces LocalInertial PhotonCalibration
  PhotonEnergy PhotonFromStability Filter Topology Set

open VectorReadings

-- A130 Small surface flux as the measured current
/-- Flat, orthonormal frame. The signed difference of opposite face
readings per unit separation approaches the measured current. -/
def Axioms.A130 (J : Probe) : Prop :=
  ∀ F : Profile, Skew F → (∀ a, F a 0 = F 0 0) →
    (∀ a i j, DifferentiableAt ℝ (fun t => F a t i j) 0) →
    ∀ b, Tendsto (VectorReadings.flux F b) (𝓝[≠] 0) (𝓝 (J F b))

end
end Theory
end

section
namespace Theory
noncomputable section
open Matrix Set Forces Axioms VectorReadings PhotonEnergy PhotonStability
  PhotonFromStability PhotonAction PhotonElimination MassiveResponse

open LightReadings

-- A131 Detection at arbitrarily long wavelengths
/-- A fixed detector threshold can be met at arbitrarily long wavelengths.
Neither the potentials nor the heavy response are prescribed. -/
def Axioms.A131 (J : Probe) (M g b d u v : ℝ) : Prop :=
  Threshold (response J) M g b d u v
end
end Theory
end

section
namespace Theory
noncomputable section
open MeasureTheory Filter Topology Matrix SpinFrame MaxwellModes
  FieldPolynomials PhotonField SpinPoincare Axioms
open scoped SchwartzMap

open MaxwellReadings

/-- A132. Emission measures the on-shell Fourier amplitude. -/
def Axioms.A132 (D : Detector) : Prop :=
  ∀ f b, ∀ᵐ p ∂MaxwellPackets.μ, D.emit f b p = amplitude f b 1 p

/-- A133. Absorption pairs with the opposite chiral amplitude. -/
def Axioms.A133 (D : Detector) : Prop :=
  ∀ f y, D.absorb f y =
  ∑ b, ∫ p, amplitude f (!b) (-1) p * y b p ∂MaxwellPackets.μ

/-- A134. Spin transport preserves the test strength pairing. -/
def Axioms.A134 (D : Detector) : Prop :=
  ∀ g f b x, (spin g b)ᵀ * matrixAt (D.change g f) b (event g x) * spin g b =
  matrixAt f b x

/-- A135. Emission intertwines changes of frame. -/
def Axioms.A135 (D : Detector) : Prop :=
  ∀ g f, D.emit (D.change g f) = D.carry g (D.emit f)

/-- A136. Absorption is invariant under joint frame transport. -/
def Axioms.A136 (D : Detector) : Prop :=
  ∀ g f v, D.absorb (D.change g f) (D.carry g v) = D.absorb f v

/-- A137. Wave readings are supported on causally related occupied points. -/
def Axioms.A137 (f g : MaxwellReadings.Test) (r : ℕ → Four × Four → ℂ) : Prop :=
  ∀ n p, r n p ≠ 0 → occupied f p.1 ∧ occupied g p.2 ∧
    SpinStatistics.interval (p.1-p.2) ≤ 0

/-- A138. Integrated wave readings converge to the antisymmetric detector signal. -/
def Axioms.A138 (D : Detector) (f g : MaxwellReadings.Test) (r : ℕ → Four × Four → ℂ) : Prop :=
  Tendsto (fun n => ∫ p, r n p) atTop (𝓝 (D.absorb f (D.emit g) - D.absorb g (D.emit f)))

/-- The support test and convergence test use the same wave observations. -/
structure Axioms.PhotonReadings (D : Detector) : Prop where
  emission : Axioms.A132 D
  absorption : Axioms.A133 D
  strength : Axioms.A134 D
  outgoing : Axioms.A135 D
  incoming : Axioms.A136 D
  wave : ∀ f g, ∃ r : ℕ → Four × Four → ℂ,
      Axioms.A137 f g r ∧ Axioms.A138 D f g r
end
end Theory
end
