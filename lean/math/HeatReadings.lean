import math.RadiationReadings
import math.RindlerReadings

/-!
# Thermal measurements on rays and local horizons

The fractional changes use one clock for the temperature and the
Doppler factor. A separate brightness measurement selects the cut.
For a horizon the rates are for individual transitions. Two independent
limits identify the entropy and energy readouts on each short pencil.
-/
namespace Theory
noncomputable section
open Filter Topology Real Set RadiationFluid Raychaudhuri

namespace HeatReadings

def follows (f clock : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), |f (t+h) / f t - 1| ≤ clock (t+h) - clock t

def brightness (P : Profile) (t : ℝ) := pressure P.a (P.temp t) * P.omega t ^ 2

/-- At the reference preparation the two counted transitions balance.
Their rate ratio is measured independently of the preparation. -/
def rates (A : RindlerReadings.Probe) (T : ℝ) : Prop :=
  ∃ j, ∀ i, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ A.p 0 i * u = A.p 0 j * v ∧
    u / v = exp ((A.energy i - A.energy j)/T)
end HeatReadings
open HeatReadings

namespace HeatReadings
variable {P : Profile} {ℏ L G η κ : ℝ}

theorem tracking {f clock : ℝ → ℝ} {t : ℝ} (hf : 0 < f t) (h : follows f clock t) :
    RadiationReadings.tracking f clock t := by
  filter_upwards [h] with r hr
  rw [div_sub_one hf.ne', abs_div,abs_of_pos hf,div_le_iff₀ hf] at hr
  exact hr.trans_eq (mul_comm _ _)

theorem intensity (P : Profile) (t : ℝ) : P.energy t = 4 * brightness P t := by
  rw [Profile.energy, Profile.tensor, null_energy]
  unfold brightness Profile.omega pressure entropyDensity
  ring

theorem thermal {A : RindlerReadings.Probe} {T : ℝ} (ht : T ≠ 0) (h : rates A T) :
    A.thermal T := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,fun i => ?_⟩
  obtain ⟨u,v,_,hv,bal,r⟩ := hj i
  have ratio : A.p 0 j / A.p 0 i = u / v := by
    rw [div_eq_div_iff (A.pos 0 i).ne' hv.ne',bal.symm,mul_comm]
  rw [ratio,r,Real.log_exp,mul_div_cancel₀ _ ht]
end HeatReadings
end
end Theory
