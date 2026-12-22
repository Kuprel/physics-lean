import math.AdSRegularSystem

/-!
# Calculus on the box for the regular Einstein–scalar system

`AdSRegularSystem` states the spherical Einstein–scalar system of U32 in the variable `y = sin² x`,
for fields that are smooth on an open box `|t| < τ`, `|y| < r`. This file collects the calculus
facts about such fields that the passage back to the coordinate `x` needs. For a field `f` that is
smooth on the box:

* at a fixed time `t` in `(-τ, τ)`, `y ↦ f (t, y)` is smooth on `(-r, r)` and has the derivative
  `dy f t y` (`hasDerivAt_dy`);
* `y ↦ dy f t y` is again smooth there, so it is differentiable (`differentiableAt_dy`);
* at a fixed `y` in `(-r, r)`, `t ↦ f (t, y)` is continuous (`continuousAt_time`);
* if `r > 1`, then at a fixed time `x ↦ f (t, sin² x)` has the derivative
  `dy f t (sin² x) · 2 sin x cos x` at every real `x` (`hasDerivAt_comp_sin_sq`).

For a solution of the regular system the product `A e^{-δ} g` is differentiable in `y`
(`Fields.Solves.hasDerivAt_flux`). The file also unfolds `g`, the energy, the speed and the flux
at a point. Only the smoothness clause of `Fields.Solves` is used here, not the equations.
-/
namespace Theory.AdSRegular
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open Fields (box)

variable {f : Field} {τ r t y : ℝ}

/-- Membership in the box, coordinate by coordinate. -/
theorem mem_box : (t, y) ∈ box τ r ↔ t ∈ Ioo (-τ) τ ∧ y ∈ Ioo (-r) r := Iff.rfl

/-- `sin² x` lies in the `y` range of the box when `r > 1`. -/
theorem sin_sq_mem (hr : 1 < r) (x : ℝ) : Real.sin x ^ 2 ∈ Ioo (-r) r :=
  ⟨by linarith [sq_nonneg (Real.sin x)], by linarith [Real.sin_sq_le_one x]⟩

/-! ## Slices of a smooth field -/

/-- At a fixed time the field is smooth in `y`. -/
theorem contDiffOn_slice (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (ht : t ∈ Ioo (-τ) τ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v => f (t, v)) (Ioo (-r) r) :=
  hf.comp (contDiff_prodMk_right t).contDiffOn fun _ hv => mem_box.2 ⟨ht, hv⟩

/-- At a fixed `y` the field is smooth in time. -/
theorem contDiffOn_slice_time (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (hy : y ∈ Ioo (-r) r) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun u => f (u, y)) (Ioo (-τ) τ) :=
  hf.comp (contDiff_prodMk_left y).contDiffOn fun _ hu => mem_box.2 ⟨hu, hy⟩

/-- At a fixed `y` the field is continuous in time. -/
theorem continuousAt_time (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : ContinuousAt (fun u => f (u, y)) t :=
  (contDiffOn_slice_time hf hy).continuousOn.continuousAt (Ioo_mem_nhds ht.1 ht.2)

/-- At a fixed time the field has the derivative `dy` in `y`. -/
theorem hasDerivAt_dy (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : HasDerivAt (fun v => f (t, v)) (dy f t y) y :=
  (((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (contDiffOn_slice hf ht)).1.differentiableAt
    (Ioo_mem_nhds hy.1 hy.2)).hasDerivAt

/-- The `y` derivative of a smooth field is again smooth in `y` at a fixed time. -/
theorem contDiffOn_dy (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (ht : t ∈ Ioo (-τ) τ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun v => dy f t v) (Ioo (-r) r) :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (contDiffOn_slice hf ht)).2

/-- The `y` derivative of a smooth field is differentiable in `y`. -/
theorem differentiableAt_dy (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : DifferentiableAt ℝ (fun v => dy f t v) y :=
  ((contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioo).1 (contDiffOn_dy hf ht)).1.differentiableAt
    (Ioo_mem_nhds hy.1 hy.2)

/-! ## Powers and the substitution `y = sin² x` -/

/-- The derivative of a square. -/
theorem hasDerivAt_pow_two {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun u => φ u ^ 2) (2 * φ x * φ') x := by
  have he : (fun u => φ u ^ 2) = fun u => φ u * φ u := funext fun u => sq (φ u)
  have hm : HasDerivAt (fun u => φ u * φ u) (φ' * φ x + φ x * φ') x := hφ.mul hφ
  rw [he]
  exact hm.congr_deriv (by ring)

/-- The derivative of a fourth power. -/
theorem hasDerivAt_pow_four {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun u => φ u ^ 4) (4 * φ x ^ 3 * φ') x := by
  have he : (fun u => φ u ^ 4) = fun u => (φ u ^ 2) ^ 2 := funext fun u => by ring
  have hm : HasDerivAt (fun u => (φ u ^ 2) ^ 2) (2 * φ x ^ 2 * (2 * φ x * φ')) x :=
    hasDerivAt_pow_two (hasDerivAt_pow_two hφ)
  rw [he]
  exact hm.congr_deriv (by ring)

/-- The derivative of `sin² x`. -/
theorem hasDerivAt_sin_sq (x : ℝ) :
    HasDerivAt (fun u => Real.sin u ^ 2) (2 * Real.sin x * Real.cos x) x :=
  hasDerivAt_pow_two (Real.hasDerivAt_sin x)

/-- The chain rule along `y = sin² x`. -/
theorem hasDerivAt_of_sin_sq {φ : ℝ → ℝ} {φ' : ℝ} (x : ℝ)
    (hφ : HasDerivAt φ φ' (Real.sin x ^ 2)) :
    HasDerivAt (fun u => φ (Real.sin u ^ 2)) (φ' * (2 * Real.sin x * Real.cos x)) x :=
  HasDerivAt.comp (h := fun u => Real.sin u ^ 2) x hφ (hasDerivAt_sin_sq x)

/-- The chain rule for a smooth field along `y = sin² x` at a fixed time. -/
theorem hasDerivAt_comp_sin_sq (hf : ContDiffOn ℝ (⊤ : ℕ∞) f (box τ r)) (hr : 1 < r)
    (ht : t ∈ Ioo (-τ) τ) (x : ℝ) :
    HasDerivAt (fun u => f (t, Real.sin u ^ 2))
      (dy f t (Real.sin x ^ 2) * (2 * Real.sin x * Real.cos x)) x :=
  hasDerivAt_of_sin_sq x (hasDerivAt_dy hf ht (sin_sq_mem hr x))

/-! ## The derived fields of the regular system -/

namespace Fields
variable {F : Fields}

/-- The value of `g` at a point. -/
theorem g_apply (F : Fields) (t y : ℝ) :
    F.g (t, y) = (1 - y) * dy F.Ψ t y - 2 * F.Ψ (t, y) := rfl

/-- The value of the energy density at a point. -/
theorem energy_apply (F : Fields) (t y : ℝ) :
    F.energy (t, y) = (1 - y) ^ 3 * (4 * y * F.g (t, y) ^ 2 + (1 - y) * F.X (t, y) ^ 2) := rfl

/-- The value of the speed at a point. -/
theorem speed_apply (F : Fields) (t y : ℝ) :
    F.speed (t, y) = F.A (t, y) * Real.exp (-F.δ (t, y)) := rfl

/-- The value of the flux at a point. -/
theorem flux_apply (F : Fields) (t y : ℝ) : F.flux (t, y) = F.speed (t, y) * F.g (t, y) := rfl

/-- The scalar of a solution is smooth on the box. -/
theorem Solves.smooth_Ψ (h : F.Solves τ r) : ContDiffOn ℝ (⊤ : ℕ∞) F.Ψ (box τ r) :=
  h.smooth _ (by simp)

/-- The velocity of a solution is smooth on the box. -/
theorem Solves.smooth_X (h : F.Solves τ r) : ContDiffOn ℝ (⊤ : ℕ∞) F.X (box τ r) :=
  h.smooth _ (by simp)

/-- The metric function `A` of a solution is smooth on the box. -/
theorem Solves.smooth_A (h : F.Solves τ r) : ContDiffOn ℝ (⊤ : ℕ∞) F.A (box τ r) :=
  h.smooth _ (by simp)

/-- The metric function `δ` of a solution is smooth on the box. -/
theorem Solves.smooth_δ (h : F.Solves τ r) : ContDiffOn ℝ (⊤ : ℕ∞) F.δ (box τ r) :=
  h.smooth _ (by simp)

/-- For a solution, `g` is differentiable in `y` at a fixed time. -/
theorem Solves.differentiableAt_g (h : F.Solves τ r) (ht : t ∈ Ioo (-τ) τ)
    (hy : y ∈ Ioo (-r) r) : DifferentiableAt ℝ (fun v => F.g (t, v)) y := by
  have h1 : DifferentiableAt ℝ (fun v => dy F.Ψ t v) y := differentiableAt_dy h.smooth_Ψ ht hy
  have h2 : DifferentiableAt ℝ (fun v => F.Ψ (t, v)) y :=
    (hasDerivAt_dy h.smooth_Ψ ht hy).differentiableAt
  have h3 : DifferentiableAt ℝ (fun v : ℝ => 1 - v) y :=
    (differentiableAt_const (1 : ℝ)).sub differentiableAt_id
  have hg : DifferentiableAt ℝ (fun v => (1 - v) * dy F.Ψ t v - 2 * F.Ψ (t, v)) y :=
    (h3.mul h1).sub (h2.const_mul 2)
  exact hg

/-- For a solution, the flux `A e^{-δ} g` has the derivative `dy` in `y` at a fixed time. -/
theorem Solves.hasDerivAt_flux (h : F.Solves τ r) (ht : t ∈ Ioo (-τ) τ) (hy : y ∈ Ioo (-r) r) :
    HasDerivAt (fun v => F.flux (t, v)) (dy F.flux t y) y := by
  have hA : DifferentiableAt ℝ (fun v => F.A (t, v)) y :=
    (hasDerivAt_dy h.smooth_A ht hy).differentiableAt
  have hδ : DifferentiableAt ℝ (fun v => F.δ (t, v)) y :=
    (hasDerivAt_dy h.smooth_δ ht hy).differentiableAt
  have hg : DifferentiableAt ℝ (fun v => F.g (t, v)) y := h.differentiableAt_g ht hy
  have hfl : DifferentiableAt ℝ
      (fun v => F.A (t, v) * Real.exp (-F.δ (t, v)) * F.g (t, v)) y :=
    (hA.mul hδ.neg.exp).mul hg
  exact hfl.hasDerivAt

end Fields
end
end Theory.AdSRegular
