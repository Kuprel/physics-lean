import FromAxioms.PairThreshold

/-!
# Total e⁺e⁻ → μ⁺μ⁻ cross section

Azimuthal integration supplies half the full solid angle per unit
scattering cosine. The full integrated phase volume already contains
the (2π)⁴ conservation factor and both outgoing shell densities.
-/
namespace FromAxioms.LeptonScattering
noncomputable section
open QEDScattering Matrix
open Soft (slash gam dot)
open Complex (I)
open scoped ComplexConjugate
open FormFactor (G g clifford square)
open Finset
open Optical Real Set Filter Topology MeasureTheory

def window (α m E δ : ℝ) :=
  phaseWindow m E δ * ((∫ z in (-1:ℝ)..1, intensity α m E z) / (2*flux E))

def crossSection (α m s : ℝ) := limUnder (𝓝[>] 0) (window α m (√s))

variable {m E s : ℝ}

theorem angular_integral (hm : 0 < m) (hE : 2*m < E) (α : ℝ) :
    (∫ z in (-1:ℝ)..1, intensity α m E z) =
      (4*π*α)^2 * (8/3) * (1+2*m^2/E^2) := by
  simp_rw [angular_law hm hE]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (g := fun z => (1-4*m^2/E^2)*z^2) intervalIntegrable_const
    ((show Continuous (fun z : ℝ => (1-4*m^2/E^2)*z^2) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_pow]
  norm_num
  ring

theorem above_threshold (hm : 0 < m) (hE : 2*m < E) (α : ℝ) :
    Tendsto (window α m E) (𝓝[>] 0)
      (𝓝 (4*π*α^2/(3*E^2)*(1+2*m^2/E^2)*√(1-4*m^2/E^2))) := by
  have hp : 0 < E := by linarith
  have hb : beta m E = √(1-4*m^2/E^2) := by
    symm
    apply (sqrt_eq_iff_mul_self_eq_of_pos (beta_bounds hm hE).1).mpr
    rw [← sq,beta,div_pow,mul_pow,radius_sq hm hE]
    field_simp
    ring
  unfold window
  have h := (phase_space hm hE).mul_const ((∫ z in (-1:ℝ)..1, intensity α m E z)/(2*flux E))
  have he : beta m E / (8*π) * ((∫ z in (-1:ℝ)..1, intensity α m E z)/(2*flux E)) =
      4*π*α^2/(3*E^2)*(1+2*m^2/E^2)*√(1-4*m^2/E^2) := by
    rw [angular_integral hm hE,cm_flux,hb]
    field_simp
    ring
  rwa [he] at h

theorem closed (hm : 0 < m) (hs : s ≤ 4*m^2) (α : ℝ) : crossSection α m s = 0 := by
  have h : √s ≤ 2*m := Real.sqrt_le_iff.mpr ⟨by positivity,by linarith⟩
  have ht := (threshold hm (sqrt_nonneg _) h).mul_const
    ((∫ z in (-1:ℝ)..1, intensity α m (√s) z)/(2*flux (√s)))
  rw [zero_mul] at ht
  exact ht.limUnder_eq

theorem muon_pair (hm : 0 < m) (hs : 4*m^2 ≤ s) (α : ℝ) :
    crossSection α m s = 4*π*α^2/(3*s)*(1+2*m^2/s)*√(1-4*m^2/s) := by
  rcases hs.eq_or_lt with he|he
  · rw [closed hm he.ge,← he,div_self (by positivity)]
    simp
  have hp : 0 < s := by nlinarith
  have ht := (above_threshold hm (Real.lt_sqrt_of_sq_lt (by linarith : (2*m)^2 < s)) α).limUnder_eq
  rw [sq_sqrt hp.le] at ht
  exact ht


end
end FromAxioms.LeptonScattering
