import math.PhotonEnergy
import math.SpectralBounds
import math.TrialBounds

/-!
# What the energy bound determines in the two-vector model

The same longitudinal quadratic form occurs with opposite signs for
temporal velocities and for spatial gradients. A common lower bound
therefore kills it. Transverse velocities give a closed bound on the
mixing, even if the kinetic form has a null direction. A nonzero
restoring mass for the lighter vector is still possible.
-/
namespace Theory.PhotonStability
noncomputable section
open PhotonEnergy PremiseLinks Filter Topology

/-- Six one-parameter trials suffice to decide stability for all amplitudes
and wave numbers. The last direction can depend on the mixing coefficient. -/
inductive EnergyProbe
  | first | second | sum | difference | rest | kinetic

def probeTrial (g : ℝ) (t : ℝ) : EnergyProbe → Trial
  | .first => .temporal t 0
  | .second => .temporal 0 t
  | .sum => .longitudinal t 1 1
  | .difference => .longitudinal t 1 (-1)
  | .rest => .longitudinal 0 t 0
  | .kinetic => .transverse t (-g*t)

def probeCoefficient (g b d u v : ℝ) : EnergyProbe → ℝ
  | .first => -(1 + b) / 2
  | .second => -v / 2
  | .sum => (1 + b + 2 * (g + d) + v) / 2
  | .difference => (1 + b - 2 * (g + d) + v) / 2
  | .rest => u / 2
  | .kinetic => (1 - g^2) / 2

def probeOffset (M u : ℝ) : EnergyProbe → ℝ
  | .sum | .difference => (u + M^2) / 2
  | _ => 0

variable {M g b d u v L : ℝ}

theorem ray_energy (i : EnergyProbe) (t : ℝ) :
    energy M g b d u v (probeTrial g t i) = probeCoefficient g b d u v i * t^2 + probeOffset M u i := by
  cases i <;> simp only [probeTrial, temporal, longitudinal, transverse_energy,
    probeCoefficient, probeOffset, longitudinalForm] <;> ring

/-- Testing opposite signs of the two spatial components controls
the off-diagonal term without a full polarization experiment. -/
theorem probe_coefficients_iff : (∀ i, 0 ≤ probeCoefficient g b d u v i) ↔
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 := by
  constructor
  · intro h
    have h₁ := h .first
    have h₂ := h .second
    have h₃ := h .sum
    have h₄ := h .difference
    have h₅ := h .rest
    have h₆ := h .kinetic
    simp only [probeCoefficient] at h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨rfl, rfl, rfl, hu, hg⟩ i
    cases i <;> simp only [probeCoefficient] <;> linarith

theorem restrictions (floor : EnergyFloor (Set.range (energy M g b d u v)) L) :
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 := by
  apply probe_coefficients_iff.mp
  intro i
  apply TrialBounds.quadratic_nonnegative (L := L) (c := probeOffset M u i)
  refine (Filter.Eventually.of_forall fun t => ?_).frequently
  rw [← ray_energy]
  exact floor _ (Set.mem_range_self _)

theorem cancellation (floor : EnergyFloor (Set.range (energy M g b d u v)) L) (x y : ℝ) :
    longitudinalForm g b d v x y = 0 := by
  obtain ⟨rfl, rfl, rfl, _⟩ := restrictions floor
  simp [longitudinalForm]

/-- The bound is sharp. Equality in the mixing bound is allowed by the energy bound. -/
theorem suffices_for_floor (M : ℝ) (hu : 0 ≤ u) (hg : g^2 ≤ 1) :
    EnergyFloor (Set.range (energy M g (-1) (-g) u 0)) 0 := by
  rintro _ ⟨trial, rfl⟩
  cases trial with
  | temporal x y => simp [temporal, longitudinalForm]
  | transverse x y =>
      rw [transverse_energy]
      have h := mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg y)
      nlinarith only [h, sq_nonneg (x + g*y)]
  | longitudinal r x y =>
      simp [longitudinal, longitudinalForm]
      positivity

theorem iff_floor :
    (∃ L, EnergyFloor (Set.range (energy M g b d u v)) L) ↔
      b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 := by
  constructor
  · rintro ⟨L, h⟩
    exact restrictions h
  · rintro ⟨rfl, rfl, rfl, hu, hg⟩
    exact ⟨0, suffices_for_floor M hu hg⟩

/-- The six rays may have separate lower bounds and be tested on
different unbounded sequences. Together they give zero as a global floor. -/
theorem six_rays_iff :
    (∀ i, ∃ l : ℝ, ∃ᶠ t : ℝ in atTop, l ≤ energy M g b d u v (probeTrial g t i)) ↔
      EnergyFloor (Set.range (energy M g b d u v)) 0 := by
  constructor
  · intro tests
    have h : ∀ i, 0 ≤ probeCoefficient g b d u v i := by
      intro i
      obtain ⟨l, hl⟩ := tests i
      simp only [ray_energy] at hl
      exact TrialBounds.quadratic_nonnegative hl
    obtain ⟨rfl, rfl, rfl, hu, hg⟩ := probe_coefficients_iff.mp h
    exact suffices_for_floor M hu hg
  · exact fun h i => ⟨0, (Filter.Eventually.of_forall fun _ =>
      h _ (Set.mem_range_self _)).frequently⟩

/-- No member of this particular list can be dropped. For each omission
the remaining five rays can be bounded below while the omitted one
is unbounded below. This does not rule out a different test design. -/
theorem probes_irredundant (M : ℝ) (i : EnergyProbe) :
    ∃ g b d u v : ℝ, (∀ j, j ≠ i →
      BddBelow (Set.range fun t => energy M g b d u v (probeTrial g t j))) ∧
      ¬ BddBelow (Set.range fun t => energy M g b d u v (probeTrial g t i)) := by
  have witness : ∃ g b d u v : ℝ, probeCoefficient g b d u v i < 0 ∧
      ∀ j, j ≠ i → 0 ≤ probeCoefficient g b d u v j := by
    cases i
    · refine ⟨0, 0, 0, 0, 0, by norm_num [probeCoefficient], ?_⟩
      intro j; cases j <;> norm_num [probeCoefficient]
    · refine ⟨0, -1, 0, 0, 1, by norm_num [probeCoefficient], ?_⟩
      intro j; cases j <;> norm_num [probeCoefficient]
    · refine ⟨0, -1, -1, 0, 0, by norm_num [probeCoefficient], ?_⟩
      intro j; cases j <;> norm_num [probeCoefficient]
    · refine ⟨0, -1, 1, 0, 0, by norm_num [probeCoefficient], ?_⟩
      intro j; cases j <;> norm_num [probeCoefficient]
    · refine ⟨0, -1, 0, -1, 0, by norm_num [probeCoefficient], ?_⟩
      intro j; cases j <;> norm_num [probeCoefficient]
    · refine ⟨2, -1, -2, 0, 0, by norm_num [probeCoefficient], ?_⟩
      intro j; cases j <;> norm_num [probeCoefficient]
  obtain ⟨g, b, d, u, v, neg, pos⟩ := witness
  refine ⟨g, b, d, u, v, fun j hj => ⟨probeOffset M u j, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩
    change probeOffset M u j ≤ energy M g b d u v (probeTrial g t j)
    rw [ray_energy]
    exact le_add_of_nonneg_left (mul_nonneg (pos j hj) (sq_nonneg t))
  · rintro ⟨l, hl⟩
    apply neg.not_ge
    apply TrialBounds.quadratic_nonnegative (L := l) (c := probeOffset M u i)
    refine (Filter.Eventually.of_forall fun t => ?_).frequently
    rw [← ray_energy]
    exact hl (Set.mem_range_self t)

/-- Even subquadratic calibration errors are allowed. Each ray can
use its own comparison set and its own cofinal sequence. -/
theorem six_comparisons {S : EnergyProbe → Set ℝ} (lower : ∀ i, BddBelow (S i))
    (error : EnergyProbe → ℝ → ℝ)
    (small : ∀ i, Tendsto (fun t => error i t / t^2) atTop (𝓝 0))
    (trial : ∀ i, ∃ᶠ t : ℝ in atTop, ∃ e ∈ S i, e ≤ energy M g b d u v (probeTrial g t i) + error i t) :
    EnergyFloor (Set.range (energy M g b d u v)) 0 := by
  have h : ∀ i, 0 ≤ probeCoefficient g b d u v i := by
    intro i
    apply TrialBounds.slope_of_trials (lower i) (tendsto_pow_atTop (by decide : 2 ≠ 0))
      (probeOffset M u i) (error i) (small i)
    refine (trial i).mono ?_
    rintro t ⟨e, he, le⟩
    rw [ray_energy, mul_comm, add_comm _ (probeOffset M u i)] at le
    exact ⟨e, he, le⟩
  obtain ⟨rfl, rfl, rfl, hu, hg⟩ := probe_coefficients_iff.mp h
  exact suffices_for_floor M hu hg

/-- Having a floor alone cannot force a zero mass term. This is a
statement about the two-vector trial family. -/
theorem mass_not_fixed (M g : ℝ) (hg : g^2 ≤ 1) :
    (∀ u : ℝ, EnergyFloor (Set.range (energy M g (-1) (-g) u 0)) 0 ↔ 0 ≤ u) := by
  intro u
  exact ⟨fun h => (restrictions h).2.2.2.1, fun hu => suffices_for_floor M hu hg⟩
end
end Theory.PhotonStability
