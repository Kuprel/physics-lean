import math.AreaCapacity
import math.MessageIndependence
import math.QuantumSheet

/-!
# Recoverable correlations in a region swept by a light sheet

The entropy attributed to the region need only dominate the entropy of
the mean quantum state. The channel, measurement, prior and message space
are arbitrary. The signed boundary balance shows the cost of retaining
information when the available area becomes small.
-/
namespace Theory
noncomputable section
open Real MeasureTheory Matrix Shannon TraceDistance Holevo Set Spacelike

namespace QuantumDecoding

variable {I Y N M J : Type*} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y]
  [Fintype N] [DecidableEq N] [Fintype M] [DecidableEq M] [Fintype J]
  {p : I → ℝ} {ρ : I → Matrix N N ℂ} {K : J → Matrix M N ℂ} {E : Y → Matrix M M ℂ}
  {X : Type*} [MeasurableSpace X] {μ : Measure X} {D : Sweep μ}
  {C : Cones X} {r : X → Set ℝ} {G ℏ A : ℝ}

omit [DecidableEq I] in
theorem basis_sufficient (c : Code p ρ) (U : Matrix.unitaryGroup N ℂ)
    (h : shannon 1 (readIn U (average p ρ)) ≤ A) :
    vonNeumann 1 (average p ρ) ≤ A :=
  (vonNeumann_le_diag_basis 1 zero_lt_one (average_pos c.nonneg c.positive) U).trans h

/-- Entropy budget in terms of the initial area alone. The terminal area
need not be zero. -/
theorem region_limit (cover : C.Covers D.L r)
    (finite : Integrable (fun y => (D.j y).onSlice (r y)) μ) (closed : D.NoLeakage)
    (hg : 0 < G) (hh : 0 < ℏ) (optics : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (last : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    D.regionEntropy r ≤ D.boundaryArea / (4 * (G * ℏ)) := by
  have nonneg : 0 ≤ D.finalArea :=
    integral_nonneg_of_ae (optics.mono fun y h => AreaCapacity.final_area_nonneg h (D.length y))
  exact (D.projection cover finite closed hg hh optics last).trans
    (div_le_div_of_nonneg_right (sub_le_self _ nonneg) (by positivity))

omit [DecidableEq I] in
theorem dependence_cost (c : Code p ρ) (q : Reader K E) :
    2 * Fano.dependence p (law ρ K E)^2 + withinCode p ρ ≤ vonNeumann 1 (average p ρ) :=
  (add_le_add_left (Fano.independence_bound c.nonneg c.total
    (fun i => (probabilities c q i).1) (fun i => (probabilities c q i).2)) _).trans
    (information c q)

omit [DecidableEq I] in
theorem dependence_area (c : Code p ρ) (q : Reader K E)
    (fit : vonNeumann 1 (average p ρ) ≤ D.regionEntropy r)
    (cover : C.Covers D.L r) (finite : Integrable (fun y => (D.j y).onSlice (r y)) μ)
    (hg : 0 < G) (hh : 0 < ℏ) (optics : ∀ᵐ y ∂μ, (D.B y).Conditions G ℏ (D.L y))
    (last : Integrable (fun y => (D.B y).area (D.L y)) μ) :
    2 * Fano.dependence p (law ρ K E)^2 + withinCode p ρ + D.produced ≤
       (D.boundaryArea - D.finalArea) / (4 * (G * ℏ)) + D.endFlux + D.sideFlux :=
  (add_le_add_left ((dependence_cost c q).trans fit) _).trans
    (D.projection_with_boundary cover finite hg hh optics last)

omit [DecidableEq I] in
/-- Any test of the message and outcome is nearly blind to replacing
the message by an independent sample if the entropy budget is small. -/
theorem decision_cost (c : Code p ρ) (q : Reader K E)
    (u : I × Y → ℝ) (hu : ∀ z, u z ∈ Icc (0:ℝ) 1) :
    2 * ((∑ z, Fano.joint p (law ρ K E) z * u z) -
      (∑ z, Fano.independent p (law ρ K E) z * u z))^2 ≤ vonNeumann 1 (average p ρ) := by
  have e := Fano.test_gap c.total (fun i => (probabilities c q i).2) u hu
  have sq := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at sq
  linarith only [sq,dependence_cost c q,internal_nonneg c]

theorem uniform_cost (c : Code (Fano.uniform I) ρ) (q : Reader K E) (guess : Y → I) :
    2 * ((1 - Fano.error (Fano.uniform I) (law ρ K E) guess) -
      1 / (Fintype.card I : ℝ))^2 ≤ vonNeumann 1 (average (Fano.uniform I) ρ) := by
  have e := Fano.uniform_gap c.total (fun i => (probabilities c q i).2) guess
  have sq := pow_le_pow_left₀ (abs_nonneg _) e 2
  rw [sq_abs] at sq
  linarith only [sq,dependence_cost c q,internal_nonneg c]

/-- Even a single perfectly recoverable equiprobable bit needs log 2
nats of entropy. This is sharper than the quadratic estimate at zero error. -/
theorem bit_cost (c : Code (Fano.uniform I) ρ) (q : Reader K E) (guess : Y → I)
    (two : 2 ≤ Fintype.card I) (ok : Fano.error (Fano.uniform I) (law ρ K E) guess = 0) :
    log 2 ≤ vonNeumann 1 (average (Fano.uniform I) ρ) := by
  have h := log_le_log (by norm_num : (0:ℝ) < 2)
    (show (2:ℝ) ≤ Fintype.card I by exact_mod_cast two)
  exact (h.trans (le_add_of_nonneg_right (internal_nonneg c))).trans (perfect c q guess ok)

end QuantumDecoding
end
end Theory
