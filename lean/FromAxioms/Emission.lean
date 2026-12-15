import FromAxioms.MetricVertex
import FromAxioms.TreePoles

/-!
# Action derivatives for a helicity polarization

Use real four-momenta. The real and imaginary parts of a complex
polarization perturb real actions separately. Recombining their first
variations gives the contraction in the complex conventions of TreePoles.
-/
namespace FromAxioms.Emission
open Forces HigherSpin QEDScattering TreePoles
noncomputable section

def vec (p : Four) : V := fun i => (p i : ℂ)

theorem dot (p r : Four) : mink (vec p) (vec r) = (minkowski p r : ℂ) := by
  simp [vec, mink, minkowski_apply]

theorem shift (p q : Four) (s t : ℝ) :
    vec (p + (s*t) • q) = shifted (vec p) (vec q) s t := by
  funext i
  simp [vec, shifted]

def pair (e : V) : Four →ₗ[ℝ] ℂ where
  toFun p := mink (vec p) e
  map_add' p r := by simp [mink, vec]; ring
  map_smul' t p := by simp [mink, vec, Complex.real_smul]; ring

def tensor (e : V) (f : ℂ →ₗ[ℝ] ℝ) : MetricVertex.Polarization :=
  LinearMap.mk₂ ℝ (fun p r => f (pair e p * pair e r))
    (by intros; rw [map_add, add_mul, map_add])
    (by intros; rw [map_smul, smul_mul_assoc, map_smul])
    (by intros; rw [map_add, mul_add, map_add])
    (by intros; rw [map_smul, mul_smul_comm, map_smul])

theorem symm (e : V) (f : ℂ →ₗ[ℝ] ℝ) (p r : Four) : tensor e f p r = tensor e f r p := by
  exact congrArg f (mul_comm (pair e p) (pair e r))

theorem trace (e : V) (f : ℂ →ₗ[ℝ] ℝ) :
    Soft.metricTrace (tensor e f) = f (mink e e) := by
  simp [Soft.metricTrace, Fin.sum_univ_four, tensor, pair, vec, mink, eta, sgn, Pi.single_apply]

def photon (e : V) (g m : ℝ) (p r : Four) : ℂ :=
  Complex.ofReal (deriv (TreeResponse.coupled minkowski g m p r (fun i => (e i).re)) 0) +
    Complex.ofReal (deriv (TreeResponse.coupled minkowski g m p r (fun i => (e i).im)) 0) * Complex.I

theorem photon_eq (e : V) (g m : ℝ) (p r : Four) :
    photon e g m p r = g * current (vec p) (vec r) e := by
  simp only [photon, (TreeResponse.minimal_scalar minkowski minkowski_symm _ _ _ _ _).deriv,
    PremiseLinks.scalarVertex, map_add, LinearMap.add_apply]
  apply Complex.ext <;>
    simp [current, mink, vec, minkowski_apply]

def gravity (e : V) (g m : ℝ) (p r : Four) : ℂ :=
  let F := fun E => deriv (TreeResponse.inMetric minkowski E
    (MetricVertex.density g E) g m p r) 0
  (F (tensor e Complex.reLm) : ℂ) + F (tensor e Complex.imLm) * Complex.I

theorem gravity_eq {e : V} (ht : mink e e = 0) (g m : ℝ) (p r : Four) :
    gravity e g m p r = g * stress (vec p) (vec r) e m := by
  have he (f : ℂ →ₗ[ℝ] ℝ) : Soft.metricTrace (tensor e f) = 0 := by
    rw [trace, ht, map_zero]
  simp only [gravity, (MetricVertex.vertex _ (symm e _) (he _) _ _ _ _).deriv,
    stress, ht, zero_mul, sub_zero, PremiseLinks.gravitonVertex, symm e _ r p]
  change (↑(g * ((pair e p * pair e r).re + (pair e p * pair e r).re)) : ℂ) +
    ↑(g * ((pair e p * pair e r).im + (pair e p * pair e r).im)) * Complex.I =
      g * (2 * pair e p * pair e r)
  push_cast
  linear_combination 2 * (g : ℂ) * Complex.re_add_im (pair e p * pair e r)


abbrev Vertex := ℝ → ℝ → Four → Four → ℂ

/-- The vertex evaluated on an arbitrary shifted line, including
an internal line of a hard graph. No mass-shell relation is needed. -/
def Rule (j : ℕ) (q : Four) (e : V) (F : Vertex) : Prop :=
  ∀ (g m : ℝ) (p : Four) (s t : ℝ),
    F g m p (p + (s*t) • q) = 2 * g * mink (vec p) e ^ j

variable {e : V} {q : Four}

theorem vector_rule (he : mink (vec q) e = 0) : Rule 1 q e (photon e) := by
  intro g m p s t
  rw [photon_eq, current, shift, transverse _ _ _ he]
  ring

theorem metric_rule (he : mink (vec q) e = 0) (ht : mink e e = 0) :
    Rule 2 q e (gravity e) := by
  intro g m p s t
  rw [gravity_eq ht, stress, shift, transverse _ _ _ he, ht]
  ring

end
end FromAxioms.Emission
