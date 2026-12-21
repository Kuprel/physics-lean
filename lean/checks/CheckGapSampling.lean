import checks.CheckGapTransfer
import checks.CheckEnergyThreshold

/-!
# A countable test of the entire energy-density spectrum

It suffices to take arbitrarily narrow real probes on the selected phase.
The exponential prefactor and its onset can depend on the probe.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress ChargeDecay MassLaplace TraceHeat
variable {m : ℝ}

def sample (U : Insertion T) (P : Phases T) (i : ℕ) :=
  TraceHeat.reading (U.pairKernel P) (probe 0 i)

theorem sample_tends (U : Insertion T) (P : Phases T) (h : T.Reconstructed)
    {t : ℝ} (d : 0 < t) :
    Tendsto (fun i => sample U P i t) atTop (𝓝 (axisPair U T.selected t)) := by
  rw [← phase_origin U P _ d]
  exact sharp (U.bounded h P d) 0 0

theorem sample_limit (U : Insertion T) (P : Phases T) (h : T.Reconstructed)
    (g : ∃ᶠ i in atTop, Antitone (scaledDrop m (sample U P i))) :
    Antitone (scaledDrop m (axisPair U T.selected)) := by
  have l (n : ℕ) : Tendsto (fun i => scaledDrop m (sample U P i) n) atTop
      (𝓝 (scaledDrop m (axisPair U T.selected) n)) :=
    ((sample_tends U P h (show 0 < (n+1:ℝ) by positivity)).sub
      (sample_tends U P h (show 0 < (↑(n+1:ℕ)+1:ℝ) by positivity))).const_mul _
  intro n j w
  by_contra! d
  obtain ⟨i,q,b⟩ := (g.and_eventually ((l n).eventually_lt (l j) d)).exists
  exact b.not_ge (q w)

theorem sample_iff (h : T.Reconstructed) (P : Phases T) :
    excludes T m ↔ ∃ᶠ i in atTop, Antitone (scaledDrop m (sample (energy P) P i)) := by
  constructor
  · intro e
    refine (Eventually.of_forall fun i => scaled_limit
      (selected_reading (energy P) P h (probe 0 i)) ?_).frequently
    unfold Insertion.law Insertion.state
    rw [energy_label]
    exact e _
  intro g
  apply of_real_tests
  intro f
  have b := smear_gap (energy P) P h (sample_limit _ _ h g) f
  unfold Insertion.law Insertion.state at b
  rw [energy_label] at b
  exact b

theorem sample_gap (h : T.Reconstructed) (P : Phases T)
    (g : ∃ᶠ i in atTop, ∃ B, ∃ᶠ n in atTop, scaledDrop m (sample (energy P) P i) n ≤ B) :
    Disjoint (operatorEnergies T) (Ioo 0 (m/2)) := by
  apply transfer h P
  refine (sample_iff h P).mpr (g.mono fun i w => ?_)
  obtain ⟨B,u⟩ := w
  exact convex_frequent (scaled_convex
    (selected_reading (energy P) P h (probe 0 i)).positive m) u

variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

theorem mass_interval (a : Energy.masses M (Iio m) = 0) :
    Disjoint M.spectrum (Ioo 0 (m/2)) :=
  (Motion.gap_iff M).mpr (by linarith only [(Energy.threshold M).mp a,energy_threshold M])

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.sample
#print axioms WilsonPublicCheck.Charge.sample_tends
#print axioms WilsonPublicCheck.Charge.sample_limit
#print axioms WilsonPublicCheck.Charge.sample_iff
#print axioms WilsonPublicCheck.Charge.sample_gap
#print axioms WilsonPublicCheck.Charge.mass_interval
