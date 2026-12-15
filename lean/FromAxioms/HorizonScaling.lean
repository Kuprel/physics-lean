import FromAxioms.PhysicalInputs
import FromAxioms.PremiseLinks
import FromAxioms.Horizon

/-!
# A horizon scaling limit

In Killing time take the accelerated scalar singularity plus an arbitrary
remainder with a finite limit at separated points. The actual redshift at
finite radius is used throughout. After multiplication by the square of the
redshift the regular part disappears. Values at the poles are never used.
This equilibrium calculation makes no assertion about late collapse radiation.
-/
namespace FromAxioms.HorizonScaling
open Horizon Unruh PhysicalInputs Filter Topology Real
noncomputable section

def regular (c κ : ℝ) (z : ℂ) : Prop :=
  Complex.sinh ((κ : ℂ) * z / (2 * c)) ≠ 0

def observed (c rs r : ℝ) (z : ℂ) (R : ℝ → ℂ) :=
  (redshift rs r : ℂ) ^ 2 *
    (vacuumOnWorldline c (hoverAcceleration c rs r) ((redshift rs r : ℂ) * z) + R r)

theorem scaling (c rs : ℝ) (hrs : 0 < rs) (z : ℂ)
    (hz : regular c (surfaceGravity c rs) z) {R : ℝ → ℂ} {v : ℂ}
    (hr : Tendsto R (𝓝[>] rs) (𝓝 v)) :
    Tendsto (fun r => observed c rs r z R) (𝓝[>] rs)
      (𝓝 (vacuumOnWorldline c (surfaceGravity c rs) z)) := by
  have h₀ : Tendsto (redshift rs) (𝓝[>] rs) (𝓝 0) := by
    have h : ContinuousAt (redshift rs) rs :=
      (continuousAt_const.sub (continuousAt_const.div continuousAt_id hrs.ne')).sqrt
    simpa [redshift, hrs.ne'] using h.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi rs))
  have hκ : Tendsto (fun r => hoverAcceleration c rs r * redshift rs r)
      (𝓝[>] rs) (𝓝 (surfaceGravity c rs)) := by
    rw [surfaceGravity_eq c rs hrs.ne']
    exact hover_times_redshift_tendsto _ _ hrs
  have hc : ContinuousAt (fun a => vacuumOnWorldline c a z) (surfaceGravity c rs) := by
    unfold vacuumOnWorldline
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (pow_ne_zero _ hz)
  have h := (hc.tendsto.comp hκ).add ((h₀.ofReal.pow 2).mul hr)
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_mul, add_zero] at h
  refine h.congr' (Eventually.of_forall fun r => ?_)
  simp only [Function.comp_apply, observed, vacuumOnWorldline, Complex.ofReal_mul, mul_assoc]
  ring

/-- An off-pole limit suffices. Neither a prescription at coincident points
nor the exact vacuum at every positive distance from the horizon is needed. -/
theorem least_period {c κ : ℝ} {W : ℂ → ℂ} (hc : 0 < c) (hk : 0 < κ)
    (state : ∀ z, regular c κ z → W z = vacuumOnWorldline c κ z) :
    IsLeast {b : ℝ | 0 < b ∧ ∀ s : ℝ, s ≠ 0 → W (s + b * Complex.I) = W s}
      (2 * π * c / κ) := by
  have hp : 0 < 2 * π * c / κ := by positivity
  refine ⟨⟨hp, ?_⟩, ?_⟩
  · intro s hs
    have h := (vacuumOnWorldline_no_smaller_period c κ _ hc hk
      (half_pos hp) (half_lt_self hp) s hs).1
    have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hk' : (κ : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    rw [state _ _, state _ h, vacuumOnWorldline_periodic c κ hc.ne' hk.ne']
    unfold regular
    rw [show (κ : ℂ) * ((s : ℂ) + ((2 * π * c / κ : ℝ) : ℂ) * Complex.I) / (2 * c)
      = (κ : ℂ) * s / (2 * c) + π * Complex.I by push_cast; field_simp,
      Complex.sinh_add_pi_mul_I]
    exact neg_ne_zero.mpr h
  · rintro b ⟨hb,he⟩
    by_contra! lt
    obtain ⟨h₁,h₂,h₃⟩ := vacuumOnWorldline_no_smaller_period c κ b hc hk hb lt 1 one_ne_zero
    have h := he 1 one_ne_zero
    rw [state _ h₂, state _ h₁] at h
    exact h₃ h

theorem temperature {G c M kB ℏ T : ℝ} {W : ℂ → ℂ} (hG : 0 < G)
    (hc : 0 < c) (hM : 0 < M) (hk : 0 < kB)
    (reading : ThermalReading W T ℏ kB)
    (limit : ∀ z, regular c (surfaceGravity c (2 * G * M / c ^ 2)) z →
      ∃ (R : ℝ → ℂ) (v : ℂ), Tendsto R (𝓝[>] (2 * G * M / c ^ 2)) (𝓝 v) ∧
        Tendsto (fun r => observed c (2 * G * M / c ^ 2) r z R)
          (𝓝[>] (2 * G * M / c ^ 2)) (𝓝 (W z))) :
    T = Scales.temperature G ℏ c kB M := by
  have hκ : 0 < surfaceGravity c (2 * G * M / c ^ 2) := by
    rw [surfaceGravity_eq _ _ (by positivity)]
    positivity
  rw [← hawking_temperature G ℏ c kB M hG hc hk hM]
  apply reading _ (least_period hc hκ ?_)
  intro z hz
  obtain ⟨R,v,hr,hw⟩ := limit z hz
  exact tendsto_nhds_unique hw (scaling _ _ (by positivity) z hz hr)

end
end FromAxioms.HorizonScaling
