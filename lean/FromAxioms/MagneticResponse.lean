import FromAxioms.BreitSpin

/-!
# Static charge and magnetic response

Use a static transverse Fourier mode with momentum 2t along z. Its
magnetic field points along y. In the weak-field limit compare the
spin-flip matrix element to −μ σᵧ B after dividing out the external
state factor 2E. The long-wavelength limit then gives the moment.
Form factors include charge and are functions of spacelike Q².
-/
namespace FromAxioms.FormFactor
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open Compton (up down)
open Real Filter Topology

def E (m t : ℝ) := √(m^2+t^2)
def sampled (F : ℝ → ℂ) (t : ℝ) := F ((2*t)^2)

def vectorPotential (t B z : ℝ) :=
  (B:ℂ)/(I*(2*t)) * Complex.exp (I*(2*t)*z)

theorem curl {t : ℝ} (ht : t ≠ 0) (B : ℝ) :
    HasDerivAt (vectorPotential t B) (B:ℂ) 0 := by
  have hu : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  apply ((((hasDerivAt_id' (0:ℝ)).ofReal_comp.const_mul (I*(2*t))).cexp).const_mul
    ((B:ℂ)/(I*(2*t)))).congr_deriv
  simp
  field_simp

def response (F₁ F₂ : ℝ → ℂ) (m t B : ℝ) : ℂ :=
  vectorPotential t B 0 * matrixElt m (E m t) t transverse 1 (sampled F₁ t) (sampled F₂ t) /
    (2*E m t) / (-(Spin.σy 1 0)*B)

def moment (F₁ F₂ : ℝ → ℂ) (m t : ℝ) := (sampled F₁ t + sampled F₂ t) / (2*E m t)

def charge (F₁ F₂ : ℝ → ℂ) (m t : ℝ) :=
  matrixElt m (E m t) t time 0 (sampled F₁ t) (sampled F₂ t) / (2*E m t)

variable {m t : ℝ}

theorem positive (hm : 0 < m) (t : ℝ) : 0 < E m t := by unfold E; positivity

theorem onShell (m t : ℝ) : E m t ^ 2 = m^2+t^2 := Real.sq_sqrt (by positivity)

theorem weak_field (hm : 0 < m) (ht : t ≠ 0) (F₁ F₂ : ℝ → ℂ) :
    Tendsto (response F₁ F₂ m t) (𝓝[≠] 0) (𝓝 (moment F₁ F₂ m t)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hu : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hb : (B:ℂ) ≠ 0 := by exact_mod_cast (show B ≠ 0 from hB)
  have he : (E m t : ℂ) ≠ 0 := by exact_mod_cast (positive hm t).ne'
  rw [response,magnetic hm (positive hm t) (onShell m t),vectorPotential,moment]
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_one,Spin.σy]
  field_simp
  simp
  ring_nf
  simp [Complex.I_sq]
  ring


variable {F₁ F₂ : ℝ → ℂ}

theorem sample_zero {F : ℝ → ℂ} (h : ContinuousAt F 0) :
    Tendsto (sampled F) (𝓝 0) (𝓝 (F 0)) := by
  have ht : Tendsto (fun t : ℝ => (2*t)^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => (2*t)^2) by fun_prop).continuousAt (x := 0)
      |>.tendsto
  exact h.tendsto.comp ht

theorem energy_zero (hm : 0 < m) :
    Tendsto (fun t => (2*(E m t:ℂ))) (𝓝 0) (𝓝 (2*(m:ℂ))) := by
  have h := (show Continuous (fun t => 2*(E m t:ℂ)) by unfold E; fun_prop).tendsto 0
  simpa [E,Real.sqrt_sq hm.le] using h

theorem static_charge (hm : 0 < m) (h₁ : ContinuousAt F₁ 0) (h₂ : ContinuousAt F₂ 0) :
    Tendsto (charge F₁ F₂ m) (𝓝 0) (𝓝 (F₁ 0)) := by
  have hu : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : Tendsto (fun t : ℝ => (t:ℂ)^2/(m:ℂ)^2) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => (t:ℂ)^2/(m:ℂ)^2) by fun_prop).tendsto 0
  have h := (((sample_zero h₁).sub (ht.mul (sample_zero h₂))).const_mul (2*(m:ℂ))).div
    (energy_zero hm) (mul_ne_zero two_ne_zero hu)
  rw [zero_mul,sub_zero,mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hu)] at h
  exact h.congr (fun t => by rw [charge,electric hm (positive hm t) (onShell m t)]; rfl)

theorem static_moment (hm : 0 < m) (h₁ : ContinuousAt F₁ 0) (h₂ : ContinuousAt F₂ 0) :
    Tendsto (moment F₁ F₂ m) (𝓝 0) (𝓝 ((F₁ 0 + F₂ 0)/(2*m))) := by
  have hu : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  exact ((sample_zero h₁).add (sample_zero h₂)).div (energy_zero hm) (mul_ne_zero two_ne_zero hu)

theorem anomaly (hm : 0 < m) (h₁ : ContinuousAt F₁ 0) (h₂ : ContinuousAt F₂ 0) :
    Tendsto (fun t => 2*(m:ℂ)*moment F₁ F₂ m t - charge F₁ F₂ m t)
      (𝓝[≠] 0) (𝓝 (F₂ 0)) := by
  have hu : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := ((static_moment hm h₁ h₂).const_mul (2*(m:ℂ))).sub (static_charge hm h₁ h₂)
  rw [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hu),add_sub_cancel_left] at h
  exact h.mono_left nhdsWithin_le_nhds


end
end FromAxioms.FormFactor
