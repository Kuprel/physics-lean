import physics.Axioms
import physics.ExperimentalConditions
import physics.LightReadings
import physics.VectorApplications
import physics.WaveReadings

/-! # On-shell consequences of the measured response operators -/
namespace Theory.WaveApplications
open Axioms ExperimentalConditions Forces

open VectorReadings QEDScattering PremiseLinks in
/-- Scalar electric vertex with a measured free polarization and a
nonsingular intermediate propagator. -/
theorem scalar {J : Probe} (flux : E102 J) (p q a : Four) (m e : ℝ)
    (hp : minkowski p p = -m^2) (hq : q ≠ 0)
    (wave : response J q a = 0) (physical : ¬ ∃ c : ℝ, a = c • q)
    (off : minkowski (p+q) (p+q) + m^2 ≠ 0) {x : ℝ}
    (inverse : (minkowski (p+q) (p+q) + m^2) * x = 1) :
    deriv (TreeResponse.coupled minkowski e m p (p+q) a) 0 * x =
      e * (minkowski p a / minkowski p q) := by
  have transverse := VectorApplications.polarization flux q a hq wave physical
  rw [(TreeResponse.minimal_scalar minkowski minkowski_symm _ _ _ _ _).deriv,
    (TreeResponse.inverse_scalar minkowski _ _ off _).mp inverse]
  exact soft_factor_from_vertex minkowski minkowski_symm p q a m e hp transverse

open WeakField MetricReadings VariationalResponse GravitonMomentum

/-- Only the quadratic, long-wavelength response is set to zero.
Nonzero linearized curvature excludes a pure coordinate change. -/
theorem gravity {D : Device} {p : Tests} {G : Type*} {s : G → Set ℝ}
    (same : A20 p) (test : MetricExperiment D p) (spectrumBound : A24 s)
    (clock : E139 s (response D)) (k : Vec) (h : Field) (sym : Sym h)
    (vac : leading (response D) k h = 0)
    (curv : ∃ i j l m, riemann k h i j l m ≠ 0) : ksq k = 0 := by
  obtain ⟨ne,eq,_⟩ := WaveReadings.linearized_einstein same test spectrumBound clock
  rw [eq k h sym,smul_eq_zero] at vac
  have zero := vac.resolve_left (mul_ne_zero (by norm_num) ne)
  exact ripples_travel_at_top_speed k h sym (fun i j => congrFun (congrFun zero i) j) curv

open PhotonEnergy PhotonStability PhotonFromStability PhotonAction PhotonElimination MassiveResponse in
/-- Either observed mode has null wave vector. Each branch retains its
own regime and the field or curvature test that rules out a gauge mode. -/
theorem null_wave {D : Device} {p : Tests} {G : Type*} {s : G → Set ℝ}
    {M g b d u v : ℝ} {J : VectorReadings.Probe}
    (same : A20 p) (test : MetricExperiment D p) (floor : A24 s)
    (clock : E139 s (response D)) (flux : E102 J)
    (vectorFloor : A24 (fun _ : Unit => Set.range (energy M g b d u v))) (heavy : 0 < M)
    (detect : E103 J M g b d u v) (k : Fin 4 → ℝ)
    (mode : (∃ A B, |ksq k| < M^2 ∧ extremum M g b d u v k 0 A B ∧
      ∃ i j, k i * A j - k j * A i ≠ 0) ∨
      (∃ h : Field, Sym h ∧ leading (response D) k h = 0 ∧
        ∃ i j l m, riemann k h i j l m ≠ 0)) : ksq k = 0 := by
  rcases mode with ⟨A,B,band,sol,vis⟩ | ⟨h,sym,sol,vis⟩
  · exact LightReadings.null_wave flux vectorFloor heavy detect band sol vis
  · exact gravity same test floor clock k h sym sol vis

end Theory.WaveApplications
