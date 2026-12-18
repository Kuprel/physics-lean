import math.PhotonTime
import math.PhotonSpectrum
import math.WickCluster

/-!
# Clustering for the Maxwell vacuum

No separation direction is excluded. In particular the step can be
timelike, spacelike or null. The time statement concerns a continuous
massless momentum distribution, not a gap assumption.
-/
namespace Theory.MaxwellReadings.Radiation
noncomputable section
open Filter Topology MeasureTheory WightmanDomain TranslationAlgebra ConnectedSpectrum
open scoped InnerProductSpace

theorem chiral_decay (f k : Test) (b : Bool) {L : Parameter} (hL : L ≠ 0) :
    Tendsto (fun t : ℝ => ⟪launch f b,
      launch (testAction (shifts (.ofAdd ((-t) • L))) k) b⟫_ℂ) atTop (𝓝 0) := by
  refine (oscillatory (kernel f k b) hL).congr' ?_
  filter_upwards with t
  rw [spectral]
  apply integral_congr_ae
  filter_upwards [chart_ae] with p hp
  rw [kernel_cone f k b hp,density]

theorem packet_decay (f k : Test) {L : Parameter} (hL : L ≠ 0) :
    Tendsto (fun t : ℝ => ⟪packet f,
      packet (testAction (shifts (.ofAdd ((-t) • L))) k)⟫_ℂ) atTop (𝓝 0) := by
  simp_rw [PiLp.inner_apply,Fintype.sum_bool]
  have h := (chiral_decay f k true hL).add (chiral_decay f k false hL)
  rw [add_zero] at h
  exact h

def steps (L : Parameter) (n : ℕ) : Shift := Multiplicative.ofAdd ((-(n : ℝ)) • L)

theorem clustering {L : Parameter} (hL : L ≠ 0) :
    Motion.Cluster state (steps L) := by
  apply FreeField.gaussian_cluster ψ _ diagonal
  intro i j
  change Tendsto (fun n => inner ℂ (ψ i) (ψ (SpinPoincare.projection (shifts (steps L n)) • j)))
    atTop (𝓝 0)
  simp_rw [lift_test]
  exact (packet_decay i j hL).comp tendsto_natCast_atTop_atTop

theorem fixed_line {L : Parameter} (hL : L ≠ 0) (v : space.F)
    (fixed : ∀ t, (axis evolution L).U t v = v) :
    v = ⟪(Ω space).val,v⟫_ℂ • (Ω space).val :=
  translation.vacuum_line (clustering hL) v (fun n => fixed (n : ℝ))

end
end Theory.MaxwellReadings.Radiation
