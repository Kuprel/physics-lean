import math.PolarizationReadings
import math.HiggsTerms

/-!
# Routing charge on a finite magnetic torus

Each size and frequency request is finite. The pickup carries the
normalized sum of the crossing charges, whereas the ordinary detector
sees the individual cell trajectories. Only the pickup is compared
between frames. No shifted intensity is a premise of the experiment.
-/

namespace Theory
noncomputable section
open Filter Topology Charges ChargeTests PolarizationRates PolarizationReadings


namespace TorusReadings

variable {A B : ArrayProbe} {l : List Kind} {u : ℝ}

/-- The two vanishing contrasts and two bounded baselines are properties
of the array functions. No detector comparison is part of the definition. -/
structure Paired (A B : ArrayProbe) (l : List Kind) : Prop where
  first : flat A l 0
  second : flat B l 1
  referenceA : Headroom A l 0
  referenceB : Headroom B l 1

/-- The two contrasts alone determine the two anomaly coefficients. -/
theorem Paired.coefficients (h : Paired A B l) :
    AnomalyTraces.anomaly l 0 0 0 1 0 = 0 ∧ AnomalyTraces.anomaly l 0 0 1 1 0 = 0 :=
  ⟨(flat_iff _ _ _).mp h.first, (flat_iff _ _ _).mp h.second⟩

theorem polarization_intensities (h : Paired A B l) :
    unchanged A l 0 ∧ unchanged B l 1 :=
  ⟨ProbeIntensities.individual A l 0 ((headroom_iff _ _ _).mp h.referenceA) h.first,
    ProbeIntensities.individual B l 1 ((headroom_iff _ _ _).mp h.referenceB) h.second⟩

/-- If the limit vanishes, for any finite request one can choose
backgrounds of norm at most one that cancel both pulses exactly. -/
theorem cancel_pulses (h : flat A l u) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (n : ℕ) (ω : ℝ) (r : Bool → ℂ), N ≤ n ∧ 0 < ω ∧ ω < ε ∧
      (∀ b, ‖r b‖ ≤ 1) ∧ ∀ b : Bool, pulse (net A l u n) ω (if b then 1 else 0) (r b) = 0 := by
  have lim : Tendsto (net A l u) atTop (𝓝 0) := by
    have t := PolarizationRates.limit A l u
    rw [(flat_iff A l u).mp h,Complex.ofReal_zero] at t
    exact t
  let ω := ε / 2
  have hp : 0 < ω := half_pos hε
  let F (b : Bool) := RayEmission.signal pickup (fun _ => 1)
    (Gauge.shiftFrame (if b then 1 else 0) 0) ω
  let d := Complex.I * (ω : ℂ)
  have hd : d ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  let r (n : ℕ) (b : Bool) := -(net A l u n * F b) / d
  have small (b : Bool) : ∀ᶠ n in atTop, ‖r n b‖ < 1 := by
    have t : Tendsto (fun n => r n b) atTop (𝓝 0) := by
      simpa only [zero_mul,neg_zero,zero_div] using ((lim.mul_const (F b)).neg.div_const d)
    exact t.norm.eventually (gt_mem_nhds (by simp))
  obtain ⟨n,hn,ht,hf⟩ := ((eventually_ge_atTop N).and ((small true).and (small false))).exists
  refine ⟨n,ω,r n,hn,hp,half_lt_self hε,?_,?_⟩
  · intro b
    cases b
    · exact hf.le
    · exact ht.le
  · intro b
    have zero (b : Bool) : pulse (net A l u n) ω (if b then 1 else 0) (r n b) = 0 := by
      rw [pulse_linear]
      change net A l u n * F b + d * (-(net A l u n * F b) / d) = 0
      rw [mul_div_cancel₀ _ hd,add_neg_cancel]
    exact zero b

/-- Compatibility is a property of the total charge. The normalized
profiles may subsequently be chosen independently at every size. -/
def compatible (l : List Kind) (u : ℝ) (n : ℕ) : Prop :=
  (l.map fun j => AnomalyTraces.weights j
    (ChiralMeasure.density MeasureWard.flat n) 0 0 u 1).sum = 0

/-- At a compatible size construct a flux for the actual profiles,
with the correct divergence at every cell. -/
theorem route {n : ℕ} (hc : compatible l u n) {z : ℕ}
    (P : FluxPump.Profile (Fin (z+1))) :
    ∃ E : Fin (z+1) → Fin (z+1) → ℝ,
      ∀ i, FluxPump.divergence E i = FluxPump.matter P l n 0 u i :=
  FluxPump.route P 0 l n 0 u hc
end TorusReadings
end
end Theory
