import math.FlightReadings
import physics.GasCalibration
import physics.ExperimentalConditions

namespace Theory
noncomputable section
open MeasureTheory Filter Topology Real Set ExperimentalConditions BoltzmannCollision BoltzmannCurrent

open FlightReadings

variable {P : Type*} [MeasurableSpace P]

theorem ExperimentalConditions.CellReadings.budget {μ : Measure P} {w : P → ℝ} {F : ℝ → P → ℝ} {t : ℝ}
    (lab : CellReadings μ w F t) : Budget μ w F t :=
  Budget.of_local lab.value lab.positive lab.smooth lab.envelope

namespace FlightReadings
variable {μ : Measure P} {ν : Measure (Channel P)}
    {p : P → Four} {f : Four → P → ℝ} {x : Four}

/-- The kinetic equation, tested against any weight that has been scanned. -/
theorem boltzmann_equation (h : FlightExperiment μ ν p f x) {φ : P → ℝ}
    (scan : FlightScan μ ν p f x φ) : tested μ ν p f x φ := by
  intro _ ht
  obtain ⟨b,hb,bound⟩ := scan.bounded
  have counts := scan.compare ht
  have limit : Tendsto (fun n => ∫ q, φ q * flight p f x n q ∂μ) atTop
      (𝓝 (∫ q, φ q * streaming p f x q ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence b scan.measurable hb bound ?_
    have d (i : Fin 4) : ∀ᵐ q ∂μ, DifferentiableAt ℝ (fun t => line f x i t q) 0 := by
      obtain ⟨s,hs,_,_,k⟩ := (h.cells i).budget.envelope
      exact k.mono fun _ hk => (hk 0 (mem_of_mem_nhds hs)).2.1
    filter_upwards [ae_all_iff.mpr d] with q hq
    exact (stream hq).const_mul _
  simp only [net] at counts
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (limit.sub_const (collision ν (f x) φ)) counts)

theorem finite (h : FlightExperiment μ ν p f x) : Integrable (production (f x)) ν := by
  rw [← log_test h.positive]
  exact h.logCounts.congr (ae_of_all _ fun u => net _ _ u)

theorem entropy_production (h : FlightExperiment μ ν p f x) :
    0 ≤ divergence (current μ p f) x ∧
    (divergence (current μ p f) x = 0 ↔ ∀ᵐ a ∂ν, pair (f x) a.1 = pair (f x) a.2) :=
  h_theorem h.positive (fun i => regular (h.cells i).budget) (finite h)
    (boltzmann_equation h h.logScan)

theorem momentum_balance (h : FlightExperiment μ ν p f x) (i : Fin 4)
    (a : Integrable (fun q => p q i * streaming p f x q) μ) :
    (∫ q, p q i * streaming p f x q ∂μ) = 0 :=
  (boltzmann_equation h (h.momentumScan i) a (integrable_momentum h.elastic _ i)).trans
    (momentum h.elastic _ i)
end FlightReadings
end
end Theory
