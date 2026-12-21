import math.RadialShellLaplacian

/-!
# Directional second derivatives of a radial mass mixture

A line through the observation point changes the squared radius by
a quadratic polynomial. The radius in the denominator of the chain
rule cancels against the derivative of the radial kernel.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

open RadialShell
variable {μ : Measure ℝ} {F : ℝ → ℝ} {r b s : ℝ}

def radius (r b s : ℝ) := √(r^2 + 2*b*s + s^2)

theorem at_zero (p : 0 < r) (b : ℝ) : radius r b 0 = r := by
  simp [radius,sqrt_sq p.le]

theorem radial_first (d : MassUV.Law F μ) (k n : ℕ) (q : 0 < r^2 + 2*b*s + s^2) :
    HasDerivAt (fun h => moment μ k n (radius r b h))
      (-(b+s)/(2*(n:ℝ)+3)*moment μ k (n+1) (radius r b s)) s := by
  have t : 0 < radius r b s := sqrt_pos.mpr q
  have j : HasDerivAt (radius r b) ((2*b + 2*s)/(2*radius r b s)) s := by
    refine (((((hasDerivAt_id' s).const_mul (2*b)).const_add (r^2)).add
      ((hasDerivAt_id' s).pow 2)).sqrt q.ne').congr_deriv ?_
    simp [radius]
  refine ((moment_diff d k n t).comp s j).congr_deriv ?_
  field_simp

theorem radial_second (d : MassUV.Law F μ) (k : ℕ) (p : 0 < r) (b : ℝ) :
    deriv (deriv fun s => moment μ k 0 (radius r b s)) 0 =
    b^2/15 * moment μ k 2 r - moment μ k 1 r/3 := by
  have q : 0 < r^2 + 2*b*0 + (0:ℝ)^2 := by simp; positivity
  have e : deriv (fun s => moment μ k 0 (radius r b s)) =ᶠ[𝓝 (0:ℝ)]
      fun s => -(b+s)/3 * moment μ k 1 (radius r b s) := by
    have c : Continuous (fun s : ℝ => r^2 + 2*b*s + s^2) := by fun_prop
    filter_upwards [c.continuousAt.eventually (lt_mem_nhds q)] with s h
    simpa using (radial_first d k 0 (show 0 < r^2 + 2*b*s + s^2 from h)).deriv
  have v := ((((hasDerivAt_id' (0:ℝ)).const_add b).neg.div_const 3).mul
    (radial_first d k 1 q)).deriv
  rw [e.deriv_eq]
  refine v.trans ?_
  simp only [Nat.cast_one,add_zero,at_zero p,Pi.neg_apply]
  ring

theorem radial_sum (d : MassUV.Law F μ) (k : ℕ) (p : 0 < r) :
    r^2/15 * moment μ k 2 r - 4*moment μ k 1 r/3 = moment μ (k+2) 0 r := by
  have h := moment_step d k 0 p
  norm_num at h
  linarith only [h]

end
end Theory.JointShell
