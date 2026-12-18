import math.AdSNorm

/-!
# Global optical radius and the radial Klein–Gordon equation

The unit sphere eigenvalue in angular momentum ℓ is ℓ(ℓ+d−2).
Both the differential expression and the radial measure transform by x = cos² ρ.
-/
namespace Theory.AdSNormal
open Real Set Filter
open scoped Topology
noncomputable section

def optical (d l μ : ℝ) (f : ℝ → ℝ) (r : ℝ) :=
  -deriv (deriv f) r - (d-1)/(sin r * cos r) * deriv f r +
    (l*(l+d-2)/(sin r)^2 + μ/(cos r)^2) * f r

def coord (r : ℝ) := cos r ^ 2
def speed (r : ℝ) := -2*sin r * cos r

variable {r : ℝ}

theorem interior (hr : r ∈ Ioo 0 (π/2)) : 0 < sin r ∧ 0 < cos r := by
  obtain ⟨h,h'⟩ := hr
  exact ⟨sin_pos_of_mem_Ioo ⟨h, by linarith⟩,cos_pos_of_mem_Ioo ⟨by linarith,h'⟩⟩

theorem coord_mem (hr : r ∈ Ioo 0 (π/2)) : coord r ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨hs,hc⟩ := interior hr
  exact ⟨sq_pos_of_pos hc, by unfold coord; nlinarith [sin_sq_add_cos_sq r]⟩

theorem coord_deriv (r : ℝ) : HasDerivAt coord (speed r) r := by
  apply ((hasDerivAt_cos r).pow 2).congr_deriv
  simp [speed]
  ring

theorem speed_deriv (r : ℝ) : HasDerivAt speed (2 - 4*coord r) r := by
  apply (((hasDerivAt_sin r).const_mul (-2)).fun_mul (hasDerivAt_cos r)).congr_deriv
  unfold coord
  linear_combination 2 * sin_sq_add_cos_sq r

theorem jacobian (d : ℝ) (hr : r ∈ Ioo 0 (π/2)) :
    bulkWeight d (coord r) * (-speed r) / 2 = (tan r)^(d-1) := by
  obtain ⟨hs,hc⟩ := interior hr
  unfold bulkWeight powers coord speed
  rw [← sin_sq, tan_eq_sin_div_cos, Real.div_rpow hs.le hc.le,
    ← rpow_natCast_mul hc.le, ← rpow_natCast_mul hs.le]
  push_cast
  rw [show 2 * (-d/2) = -d by ring, show 2 * (d/2-1) = d-1-1 by ring,
    rpow_neg hc.le, rpow_sub_one hs.ne', rpow_sub_one hc.ne']
  have hn := (Real.rpow_pos_of_pos hc d).ne'
  field_simp

theorem optical_eq (d l μ : ℝ) {f : ℝ → ℝ}
    (h₁ : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ f x)
    (h₂ : ∀ x ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ (deriv f) x)
    (hr : r ∈ Ioo 0 (π/2)) :
    optical d l μ (f ∘ coord) r = radial d l μ f (coord r) := by
  have h := coord_mem hr
  have e : deriv (f ∘ coord) =ᶠ[𝓝 r] (fun s => (deriv f ∘ coord) s * speed s) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs
    exact ((h₁ _ (coord_mem hs)).hasDerivAt.comp s (coord_deriv s)).deriv
  have hder := ((h₂ _ h).hasDerivAt.comp r (coord_deriv r)).fun_mul (speed_deriv r)
  obtain ⟨hs,hc⟩ := interior hr
  unfold optical radial
  rw [e.deriv_eq, hder.deriv, e.eq_of_nhds]
  simp only [Function.comp_apply,coord,speed, ← sin_sq]
  have hs' := hs.ne'
  have hc' := hc.ne'
  field_simp
  ring

theorem mode_optical (d l Δ μ : ℝ) (hm : Δ*(Δ-d) = μ) (hb : 0 < left d Δ) (n : ℕ)
    (hr : r ∈ Ioo 0 (π/2)) :
    optical d l μ (mode d l Δ n ∘ coord) r =
      (2*n+l+Δ)^2 * (mode d l Δ n ∘ coord) r := by
  refine (optical_eq d l μ ?_ ?_ hr).trans (mode_eigen d l Δ μ hm hb n (coord_mem hr))
  · intro x hx
    exact (powers_deriv _ _ hx).differentiableAt.mul
      ((poly_smooth _ _ n).differentiable (by norm_num) x)
  · intro x hx
    let u := poly (left d Δ) (right d l) n
    have hu : ContDiff ℝ 2 u := poly_smooth _ _ _
    have e : deriv (mode d l Δ n) =ᶠ[𝓝 x] (fun y =>
        envelope l Δ y * (deriv u y + slope (Δ/2) (l/2) y * u y)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact first _ _ (hu.differentiable (by norm_num) y) hy
    exact ((powers_deriv (Δ/2) (l/2) hx).differentiableAt.mul
      (((hu.deriv' (n := 1)).differentiable one_ne_zero x).add
        ((slope_deriv (Δ/2) (l/2) hx).differentiableAt.mul
          (hu.differentiable (by norm_num) x)))).congr_of_eventuallyEq e

end
end Theory.AdSNormal
