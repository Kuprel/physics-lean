import math.PhotonSource

/-!
# Two derivatives from shrinking flux comparisons

A reading may initially inspect the entire field profile along each
coordinate line. The shrinking-face rule makes only the slopes relevant
for differentiable profiles. The energy argument uses a common vacuum
offset and one closed spectrum for all two-vector trials.
-/
namespace Theory
noncomputable section
open Matrix CoordinateChange Forces LocalInertial PhotonCalibration
  PhotonEnergy PhotonFromStability Filter Topology Set

namespace VectorReadings

abbrev Profile := Fin 4 → ℝ → Mat 4 ℝ
abbrev Probe := Profile → Fin 4 → ℝ

def Skew (F : Profile) := ∀ a t, (F a t)ᵀ = -F a t

def flux (F : Profile) (b : Fin 4) (t : ℝ) :=
  ∑ a, sgn a * (t⁻¹ * (F a t a b - F a 0 a b))

def line (M : Mat 4 ℝ) (N : Fin 4 → Mat 4 ℝ) : Profile :=
  fun a t => M + t • N a

def law (J : Probe) : Law := fun _ _ M N => J (line M N)

def response (J : Probe) (k A : Fin 4 → ℝ) := J (line 0 (planeJet k A))

def derivativeProbe : Probe :=
  fun F b => ∑ a, sgn a * deriv (fun t => F a t a b) 0

/-- Existence and uniqueness of the limiting readout do not require
skew symmetry or agreement at the origin. -/
theorem flux_limit {F : Profile}
    (diff : ∀ a i j, DifferentiableAt ℝ (fun t => F a t i j) 0) (b : Fin 4) :
    Tendsto (flux F b) (𝓝[≠] 0) (𝓝 (derivativeProbe F b)) := by
  unfold flux derivativeProbe
  apply tendsto_finsetSum
  intro a _
  apply tendsto_const_nhds.mul
  simpa only [zero_add,smul_eq_mul] using
    hasDerivAt_iff_tendsto_slope_zero.mp (diff a a b).hasDerivAt

theorem derivative_source {F : Profile} {N : Fin 4 → Mat 4 ℝ}
    (diff : ∀ a i j, HasDerivAt (fun t => F a t i j) (N a i j) 0) :
    derivativeProbe F = source N := by
  funext b
  exact Finset.sum_congr rfl fun a _ => congrArg (sgn a * ·) (diff a a b).deriv

/-- Only skew linear profiles are needed for the coordinate law and
the plane-wave symbol. No behavior on other profiles is prescribed. -/
def LinearReadout (J : Probe) : Prop :=
  ∀ M : Mat 4 ℝ, ∀ N : Fin 4 → Mat 4 ℝ, Mᵀ = -M → (∀ a, (N a)ᵀ = -N a) →
    J (line M N) = source N

theorem derivative_linear : LinearReadout derivativeProbe := by
  intro M N _ _
  apply derivative_source
  intro a i j
  simpa [line] using (((hasDerivAt_id' (0:ℝ)).mul_const (N a i j)).const_add (M i j))

variable {J : Probe}

theorem LinearReadout.calibrated (h : LinearReadout J) {R : Type*} [CommRing R] [Algebra ℝ R]
    (δ : Fin 4 → Derivation ℝ R R) (p : R →ₐ[ℝ] ℝ) (x : Fin 4 → R)
    (hx : Coordinates δ x) : Calibrated δ p x (law J) := by
  intro M N hm hn
  simp only [law,LocalInertial.value,LocalInertial.slope δ p x hx]
  exact h M N hm hn

/-- Substituting a plane-wave potential gives the two-derivative
Maxwell symbol, with its normalization fixed by the flux comparison. -/
theorem LinearReadout.maxwell (h : LinearReadout J) : response J = candidate1 1 (-1) := by
  funext k A
  have hn (i : Fin 4) : (planeJet k A i)ᵀ = -planeJet k A i := by
    ext a b
    simp only [planeJet,transpose_apply,of_apply,Matrix.neg_apply]
    ring
  rw [response,h 0 _ (by simp) hn]
  funext b
  simpa only [source,planeJet,of_apply,← mul_assoc] using maxwell_field_strength k A b

end VectorReadings
end
end Theory
