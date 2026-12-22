import math.AdSTotalMass

/-!
# Small initial data control the full mass

The velocity in U32 is Π itself. A constant pointwise bound on Π
does not compensate for the divergent radial volume element.
The reflecting equation forces both Π and its first radial derivative
to vanish at infinity. Two mean-value estimates then suffice with just
the C² smallness in the target.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set Filter Topology

variable {v : ℝ → ℝ} {x b ε : ℝ}

theorem zero_jet {g : ℝ → ℝ} (d : DifferentiableAt ℝ v b)
    (a : HasDerivAt g 0 b) (z : g b = 0) (e : v =ᶠ[𝓝[<] b] g) :
    v b = 0 ∧ deriv v b = 0 := by
  have q : v b = g b := tendsto_nhds_unique_of_eventuallyEq
    d.continuousAt.continuousWithinAt a.continuousAt.continuousWithinAt e
  refine ⟨q.trans z,(uniqueDiffWithinAt_Iio _).eq_deriv _ d.hasDerivAt.hasDerivWithinAt ?_⟩
  exact a.hasDerivWithinAt.congr_of_eventuallyEq e q

theorem taylor (p : x ≤ b) (q : 0 ≤ ε)
    (h : Differentiable ℝ v) (g : Differentiable ℝ (deriv v))
    (z : v b = 0 ∧ deriv v b = 0) (d : ∀ y ∈ Icc x b, |deriv (deriv v) y| ≤ ε) :
    |v x| ≤ ε*(b-x)^2 := by
  have u (y : ℝ) (hy : y ∈ Icc x b) : ‖deriv v y‖ ≤ ε*(b-x) := by
    have a := Convex.norm_image_sub_le_of_norm_deriv_le (C := ε)
      (fun r _ => g r) (fun r k => by rw [Real.norm_eq_abs]; exact d r k)
      (convex_Icc x b) (right_mem_Icc.mpr p) hy
    rw [z.2,sub_zero,Real.norm_eq_abs (y-b),abs_of_nonpos (sub_nonpos.mpr hy.2)] at a
    exact a.trans (mul_le_mul_of_nonneg_left (by linarith [hy.1]) q)
  have a := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun r _ => h r) u (convex_Icc x b) (right_mem_Icc.mpr p) (left_mem_Icc.mpr p)
  rw [z.1,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr p)] at a
  linarith only [a]

theorem cosine_distance (p : x ∈ Icc (0:ℝ) (π/2)) :
    π/2 - x ≤ π/2 * cos x := by
  have a := one_sub_mul_le_cos p.1 p.2
  have t := mul_le_mul_of_nonneg_left a pi_div_two_pos.le
  refine le_trans (le_of_eq ?_) t
  have q := pi_pos
  field_simp

variable {s : Evolution} {T : ℝ} {k : ℕ}

def smallScalar (s : Evolution) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) (π/2), ∀ i ≤ k,
    |iteratedDeriv i (fun y => s.ψ (0,y)) x| +
      |iteratedDeriv i (fun y => s.velocity (0,y)) x| ≤ ε

theorem scalar_small (a : s.small k ε) : smallScalar s k ε :=
  fun x p => (a x p).2

theorem slope_bound (a : smallScalar s k ε) (b : 1 ≤ k) (p : x ∈ Icc (0:ℝ) (π/2)) :
    |slope s (0,x)| ≤ 5*ε := by
  have u := a x p 0 (Nat.zero_le _)
  have w := a x p 1 b
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at u w
  have l : |radial s.ψ 0 x| ≤ ε := by
    unfold radial
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) w
  have r : |s.ψ (0,x)| ≤ ε := le_trans (le_add_of_nonneg_right (abs_nonneg _)) u
  rw [slope,dx]
  refine le_trans (abs_sub _ _) ?_
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have e := mul_le_mul_of_nonneg_right (abs_cos_le_one x) (abs_nonneg (radial s.ψ 0 x))
  have f := mul_le_mul_of_nonneg_right (abs_sin_le_one x) (abs_nonneg (s.ψ (0,x)))
  linarith only [e,f,l,r]

variable (h : s.solves T)
include h

theorem velocity_jet (u : 0 ≤ T) :
    s.velocity (0,π/2) = 0 ∧ radial s.velocity 0 (π/2) = 0 := by
  let g (x : ℝ) := cos x^4 * dt s.ψ (0,x) / s.speed (0,x)
  have a := speed_pos h (left_mem_Icc.mpr u) (right_mem_Icc.mpr pi_div_two_pos.le)
  have d : HasDerivAt g 0 (π/2) := by
    have l := (((hasDerivAt_cos (π/2)).pow 4).mul
      (space_deriv (smooth_dt (smooth_ψ s)) 0 (π/2))).div
        (space_deriv (smooth_speed s) 0 (π/2)) a.ne'
    apply l.congr_deriv
    simp
  refine zero_jet (v := fun x => s.velocity (0,x))
    (space_deriv (smooth_velocity s) 0 _).differentiableAt d (by simp [g]) ?_
  filter_upwards [Ioo_mem_nhdsLT pi_div_two_pos] with y hy using
    velocity_falloff h (left_mem_Icc.mpr u) hy

theorem velocity_bound (u : 0 ≤ T) (a : smallScalar s k ε) (b : 2 ≤ k)
    (q : 0 ≤ ε) (p : x ∈ Icc (0:ℝ) (π/2)) :
    |s.velocity (0,x)| ≤ ε*(π/2)^2 * cos x^2 := by
  let v (y : ℝ) := s.velocity (0,y)
  have dv : Differentiable ℝ (deriv v) :=
    fun y => (space_deriv (smooth_dx (smooth_velocity s)) 0 y).differentiableAt
  have e (y : ℝ) (hy : y ∈ Icc x (π/2)) : |deriv (deriv v) y| ≤ ε := by
    have l := a y ⟨p.1.trans hy.1,hy.2⟩ 2 b
    simp only [iteratedDeriv_succ,iteratedDeriv_zero] at l
    exact le_trans (le_add_of_nonneg_left (abs_nonneg _)) l
  have d : Differentiable ℝ v :=
    fun y => (space_deriv (smooth_velocity s) 0 y).differentiableAt
  refine (taylor p.2 q d dv (velocity_jet h u) e).trans ?_
  rw [mul_assoc,← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr p.2)
    (cosine_distance p) 2) q

end
end Theory.AdSConcentration
