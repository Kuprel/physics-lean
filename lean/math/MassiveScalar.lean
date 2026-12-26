import math.MassiveModes

/-!
# The charged massive scalar at spacelike separation

Work in an equal-time frame with the separation along the third axis.
The same L² space and charged field operators as in `ScalarField` suffice.
We cut the individual positive-energy profiles down to the massive shell
before computing their two vacuum orderings. The pointwise functions used
for the locality test are extended by zero outside the spacelike region.
No timelike boundary value or value on the cone is asserted here.
-/

namespace Theory.MassiveScalar
noncomputable section
open MeasureTheory Set Filter Topology SpectralBoost SpinStatistics PremiseLinks MassiveModes
open scoped InnerProductSpace ComplexConjugate

variable {ε : ℝ}

theorem square_integrable (m : ℝ) (he : 0 < ε) (r : ℝ) :
    MemLp ((region m).indicator (ScalarField.profile ε 0 r)) 2 VacuumModes.quadrant :=
  (ScalarField.square_integrable he 0 r).indicator (isOpen_region m).measurableSet.nullMeasurableSet

def packet (m : ℝ) (he : 0 < ε) (r : ℝ) : ScalarField.H :=
  (square_integrable m he r).toLp _

theorem packet_inner (m : ℝ) (he : 0 < ε) (l r : ℝ) :
    ⟪packet m he l, packet m he r⟫_ℂ = LocalSpin.W (spectrum m) ε (l-r) := by
  rw [L2.inner_def, LocalSpin.W]
  change _ = ∫ p in region m, _ ∂(volume : Measure Mom)
  rw [← restrict_quadrant, ← integral_indicator (isOpen_region m).measurableSet]
  apply integral_congr_ae
  filter_upwards [(square_integrable m he l).coeFn_toLp, (square_integrable m he r).coeFn_toLp]
    with p h₁ h₂
  rw [packet,packet,h₁,h₂,RCLike.inner_apply']
  by_cases hp : p ∈ region m
  · simp only [indicator_of_mem hp, ScalarField.overlap, VacuumModes.wave, ← Complex.exp_add]
    congr 1
    unfold energy
    push_cast
    linear_combination ((ε:ℂ)*p.1 + ε*p.2) * Complex.I_sq
  · simp [indicator_of_notMem hp]

theorem charges (m q : ℝ) (κ lam : ℂ) (he : 0 < ε) (r : ℝ) (p : ScalarField.State) :
    let f := packet m he r
    ScalarField.Q q (ScalarField.phi κ lam f p) - ScalarField.phi κ lam f (ScalarField.Q q p)
      = (-(q : ℂ)) • ScalarField.phi κ lam f p ∧
    ScalarField.Q q (ScalarField.phiStar κ lam f p) - ScalarField.phiStar κ lam f (ScalarField.Q q p)
      = (q : ℂ) • ScalarField.phiStar κ lam f p :=
  ScalarField.charges q κ lam _ p

abbrev Event := SpinFrame.Four

def regulated (m : ℝ) (κ lam : ℂ) (ζ : ℝ) (x : Event) (ε : ℝ) :=
  if he : 0 < ε then
    ScalarField.value κ lam ζ (packet m he 0) (packet m he (Real.sqrt (interval x)))
  else 0

def C (m : ℝ) (κ lam : ℂ) (ζ : ℝ) (x : Event) :=
  if 0 < interval x then limUnder (𝓝[>] (0:ℝ)) (regulated m κ lam ζ x) else 0

end
end Theory.MassiveScalar
