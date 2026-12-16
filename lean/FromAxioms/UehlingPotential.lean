import FromAxioms.UehlingPairing

/-!
# The Uehling correction to the static potential

Use the subtracted vacuum-polarization factor multiplying the static
exchange kernel. In natural units α is the fine-structure constant.
The sign of the potential is set by the product of the two charges.
-/
namespace FromAxioms.Uehling
noncomputable section
open Real Set Filter MeasureTheory Topology
open QEDCoulomb FourierTransform
open scoped SchwartzMap

def correction (α m q₁ q₂ ε : ℝ) (x : Space) :=
  potential q₁ q₂ ε x * (2*α/(3*π) * shape m ‖x‖)

def scale (α q₁ q₂ ε : ℝ) := q₁*q₂/ε * (2*α/(3*π))

theorem scale_eq (α m q₁ q₂ ε : ℝ) (x : Space) :
    correction α m q₁ q₂ ε x = scale α q₁ q₂ ε * ((4*π*‖x‖)⁻¹ * shape m ‖x‖) := by
  simp only [correction,potential,scale,div_eq_mul_inv,mul_inv]
  ring

theorem exchange_factor (ξ q₁ q₂ ε : ℝ) (k : Space) :
    staticKernel ξ q₁ q₂ ε k = q₁*q₂/ε / Q k := by
  rw [static_kernel_eq,Q]
  simp only [div_eq_mul_inv,mul_inv,mul_pow]
  ring

theorem uehling {m : ℝ} (hm : 0 < m) (ξ α q₁ q₂ ε : ℝ) (φ : 𝓢(Space, ℂ)) :
    (∫ k, (staticKernel ξ q₁ q₂ ε k * dispersion α m (Q k)) • (𝓕 φ) k) =
      ∫ x, correction α m q₁ q₂ ε x • φ x := by
  have h (x : Space) : correction α m q₁ q₂ ε x • φ x =
      scale α q₁ q₂ ε • (((4*π*‖x‖)⁻¹ * shape m ‖x‖) • φ x) := by rw [scale_eq,mul_smul]
  simp_rw [h]
  rw [integral_smul,superposition hm,← integral_smul]
  apply integral_congr_ae
  filter_upwards [show ∀ᵐ k : Space, k ≠ 0 by simp [ae_iff]] with k hk
  have hp : 0 < Q k := by unfold Q; have := norm_pos_iff.mpr hk; positivity
  rw [exchange_factor,div_mul_eq_mul_div, mul_div_assoc,resolvent hm hp,← mul_smul,scale,transform]
  rw [mul_assoc]

theorem exponential_bound {m : ℝ} (hm : 0 < m) (α q₁ q₂ ε : ℝ) {x : Space} (hx : x ≠ 0) :
    |correction α m q₁ q₂ ε x| ≤
      |scale α q₁ q₂ ε| * (3/(16*π*m) * (‖x‖^2)⁻¹ * exp (-(2*m*‖x‖))) := by
  have hr := norm_pos_iff.mpr hx
  have hs := (tail_bound hm hr).2.1
  rw [scale_eq,abs_mul,abs_of_nonneg (show 0 ≤ (4*π*‖x‖)⁻¹ * shape m ‖x‖ by positivity)]
  exact mul_le_mul_of_nonneg_left (radial_bound hm hr) (abs_nonneg _)


end
end FromAxioms.Uehling
