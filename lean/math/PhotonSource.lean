import math.StaticExperiments
import math.PhotonFromStability

/-!
# What the source predicates determine about a free photon

Assume a spectral lower bound. For a variational model each trial energy,
including a common vacuum offset, must majorize some spectral energy.
This comparison is weaker than requiring trials to be eigenstates.
-/
namespace Theory.PhotonSource
noncomputable section
open StaticExperiments PhotonEnergy PhotonStability PhotonFromStability Set Filter Topology

variable {M g b d u v : ℝ}

/-- One comparison set for each ray, allowing both a fixed offset
and any other error negligible relative to the squared amplitude. -/
def ProbeBounds (S : EnergyProbe → Set ℝ) (M g b d u v : ℝ) :=
  ∃ error : EnergyProbe → ℝ → ℝ,
    (∀ i, Tendsto (fun t => error i t / t^2) atTop (𝓝 0)) ∧
    ∀ i, ∃ᶠ t : ℝ in atTop, ∃ e ∈ S i, e ≤ energy M g b d u v (probeTrial g t i) + error i t

theorem ProbeBounds.of_all {S : Set ℝ} {vac : ℝ}
    (trials : ∀ x, ∃ e ∈ S, e ≤ vac + energy M g b d u v x) :
    ProbeBounds (fun _ => S) M g b d u v := by
  refine ⟨fun _ _ => vac, fun _ =>
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).const_div_atTop vac, fun i => ?_⟩
  exact (Eventually.of_forall fun t => by
    rw [add_comm]
    exact trials (probeTrial g t i)).frequently

variable {S : EnergyProbe → Set ℝ}

theorem ProbeBounds.floor (trial : ProbeBounds S M g b d u v) (lower : ∀ i, BddBelow (S i)) :
    PremiseLinks.EnergyFloor (range (energy M g b d u v)) 0 := by
  obtain ⟨error, small, compare⟩ := trial
  exact six_comparisons lower error small compare

/-- The bounds fix b, d and v and give 0 ≤ u and g² ≤ 1. The light-mode
criterion holds for every coefficient choice. The heavy mass may have
either sign or be zero. -/
theorem ProbeBounds.identification (trial : ProbeBounds S M g b d u v)
    (lower : ∀ i, BddBelow (S i)) :
    b = -1 ∧ d = -g ∧ v = 0 ∧ 0 ≤ u ∧ g^2 ≤ 1 ∧
      (lightMode M g b d u v ↔ u = 0) := by
  obtain ⟨hb, hd, hv, hu, hg⟩ := restrictions (trial.floor lower)
  exact ⟨hb, hd, hv, hu, hg, massless_iff⟩

/-- One neutral pair with a positive inverse-square signal and a screen
that has no net effect on the source contribution. -/
def pair : StaticTest Unit Unit where
  pair := ()
  sourceCharge := fun _ => 0
  probeCharge := fun _ => 0
  neutral := ⟨rfl,rfl⟩
  sourceRadius := fun _ => 1
  probeRadius := fun _ => 1
  bare := fun _ r => r⁻¹ ^ 2
  screened := fun _ _ r => r⁻¹ ^ 2
  admissible := fun _ _ _ => True
end
end Theory.PhotonSource
