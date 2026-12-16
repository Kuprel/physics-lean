import FromAxioms.CurvatureDensity
import FromAxioms.Scales

/-!
# Noether-charge entropy of a stationary bifurcate horizon

The Noether prescription uses the charge of the Killing field normalized
to unit surface gravity, multiplied by 2π k_B / ℏ. We keep the actual
nonzero surface gravity κ and divide the computed charge by κ. The area
measure can be any finite measure on the bifurcation surface. Events use
adapted orthonormal frames which may vary across that surface.

For Einstein gravity this calculation fixes the entropy itself for the
specified Lagrangian. There is no integration of the first law and no
assumption of proportionality to area. For R + αR² the correction involves
the surface integral of scalar curvature, which need not be constant.
-/

namespace FromAxioms.WaldEntropy
noncomputable section
open BifurcationCharge CurvatureDensity MeasureTheory Set
open scoped Real

variable {A ι X : Type*} [CommRing A] [Algebra ℝ A] [Fintype ι] [MeasurableSpace X]
  (μ : Measure X) (p : X → Event ι A)

def entropy (ℏ kB κ : ℝ) := 2*π*kB / (ℏ*κ) * ∫ x, (p x).pullback ∂μ

def area := μ.real univ

variable {μ p} {κ G ℏ c kB Λ α : ℝ}

/-- General stationary formula for a covariant density algebraic in
curvature. The derivative is taken at fixed non-curvature fields. -/
theorem wald (hk : κ ≠ 0) (f : X → Curv → ℝ)
    (hs : ∀ᵐ x ∂μ, (p x).Stationary κ)
    (df : ∀ᵐ x ∂μ, Gradient (f x) (p x).R (p x).momentum)
    (hi : Integrable (fun x => deriv (fun t : ℝ => f x ((p x).R + t • plane boost)) 0) μ) :
    Integrable (fun x => (p x).pullback) μ ∧
    entropy μ p ℏ kB κ = 2*π*kB / ℏ *
      ∫ x, deriv (fun t : ℝ => f x ((p x).R + t • plane boost)) 0 ∂μ := by
  have he : (fun x => (p x).pullback) =ᵐ[μ]
      fun x => κ * deriv (fun t : ℝ => f x ((p x).R + t • plane boost)) 0 := by
    filter_upwards [hs,df] with x h d
    exact h.wald d
  refine ⟨(hi.const_mul κ).congr he.symm,?_⟩
  rw [entropy, integral_congr_ae he, integral_const_mul, ← mul_assoc,
    div_mul_eq_div_div,div_mul_cancel₀ _ hk]

variable [IsFiniteMeasure μ]

/-- For (R − 2Λ + αR²)c³/(16πG) the Wald density is
k_B(1 + 2αR)/(4ℓ_P²), including when R varies over the cut. -/
theorem curvature_squared (hk : κ ≠ 0) (hg : 0 < G) (hc : 0 < c) (hh : 0 < ℏ)
    (hs : ∀ᵐ x ∂μ, (p x).Stationary κ)
    (df : ∀ᵐ x ∂μ, Gradient (density G c Λ α) (p x).R (p x).momentum)
    (hi : Integrable (fun x => scalar (p x).R) μ) :
    entropy μ p ℏ kB κ = kB * (area μ + 2 * α * (∫ x, scalar (p x).R ∂μ)) /
      (4 * (G * ℏ / c^3)) := by
  have h := hi.const_mul (2*α)
  have hu : Integrable (fun _ : X => (1:ℝ)) μ := integrable_const _
  have hd : Integrable (fun x =>
      deriv (fun t : ℝ => density G c Λ α ((p x).R + t • plane boost)) 0) μ := by
    simp only [normal_deriv]
    exact (hu.add h).const_mul _
  rw [(wald hk (fun _ => density G c Λ α) hs df hd).2]
  simp only [normal_deriv]
  rw [integral_const_mul,integral_add hu h,integral_const_mul,integral_const,smul_eq_mul,
    mul_one,area]
  have hp := Real.pi_pos
  field_simp
  ring

/-- Einstein gravity needs no integrability hypothesis on the curvature. -/
theorem einstein (hk : κ ≠ 0) (hg : 0 < G) (hc : 0 < c) (hh : 0 < ℏ)
    (hs : ∀ᵐ x ∂μ, (p x).Stationary κ)
    (df : ∀ᵐ x ∂μ, Gradient (density G c Λ 0) (p x).R (p x).momentum) :
    entropy μ p ℏ kB κ = kB * area μ / (4 * (G * ℏ / c^3)) := by
  have hd : Integrable (fun x =>
      deriv (fun t : ℝ => density G c Λ 0 ((p x).R + t • plane boost)) 0) μ := by
    simp only [normal_deriv,mul_zero,zero_mul,add_zero,mul_one]
    exact integrable_const _
  rw [(wald hk (fun _ => density G c Λ 0) hs df hd).2]
  simp only [normal_deriv,mul_zero,zero_mul,add_zero,mul_one,integral_const,smul_eq_mul,area]
  have hp := Real.pi_pos
  field_simp
  ring

theorem schwarzschild (hk : κ ≠ 0) (hg : 0 < G) (hc : 0 < c) (hh : 0 < ℏ)
    (hs : ∀ᵐ x ∂μ, (p x).Stationary κ)
    (df : ∀ᵐ x ∂μ, Gradient (density G c 0 0) (p x).R (p x).momentum)
    (M : ℝ) (ha : area μ = Scales.area G c M) :
    entropy μ p ℏ kB κ = Scales.entropy G ℏ c kB M := by
  rw [einstein hk hg hc hh hs df,ha,Scales.entropy_eq_area_law G ℏ c kB M hg hh hc]

end
end FromAxioms.WaldEntropy
