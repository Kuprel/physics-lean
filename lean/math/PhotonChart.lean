import math.PhotonCone

/-!
# Jacobian of the two-null-coordinate photon chart

The volume factor is exactly 4π times the energy. Division by the energy
therefore recovers the chart measure with a constant normalization.
-/
namespace Theory.MaxwellReadings.PhotonCone
noncomputable section
open MeasureTheory Real Set Wigner LightMeasure Matrix

variable {x : Momentum}

theorem radial (h : x ∈ patch) :
    HasFDerivAt radius
      ((1 / (2 * radius x)) • ((4 * x 1) • proj3 2 + x 2 • ((4:ℝ) • proj3 1))) x := by
  have hp := Real.sqrt_pos.mp (radius_pos h)
  have u := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 1 x
  have v := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 2 x
  exact (((u.const_mul 4).mul v).sqrt hp.ne')

private theorem det (u v r a t : ℝ) (hr : 0 < r) :
    (!![-sin t * a * r, cos t * (2*v/r), cos t * (2*u/r);
        cos t * a * r, sin t * (2*v/r), sin t * (2*u/r);
        0, 1, -1] : Matrix (Fin 3) (Fin 3) ℝ).det = 2*a*(u+v) := by
  rw [Matrix.det_fin_three]
  simp
  field_simp
  linear_combination a*(u+v) * Real.sin_sq_add_cos_sq t

theorem jacobian (h : x ∈ patch) :
    HasFDerivAt into (fderiv ℝ into x) x ∧
      |(fderiv ℝ into x).det| = 4*π*energyOf 0 (into x) := by
  let R := (1 / (2 * radius x)) • ((4 * x 1) • proj3 2 + x 2 • ((4:ℝ) • proj3 1))
  let T := (2*π) • proj3 0
  let L : Momentum →L[ℝ] Momentum := ContinuousLinearMap.pi
    ![radius x • (-sin (angle x) • T) + cos (angle x) • R,
      radius x • (cos (angle x) • T) + sin (angle x) • R,
      proj3 1 - proj3 2]
  have dt : HasFDerivAt angle T x :=
    (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) 0 x).const_mul _
  have dl : HasFDerivAt into L x := by
    rw [show into = _ from funext coords]
    apply hasFDerivAt_pi.mpr
    intro i
    fin_cases i
    · exact (radial h).mul dt.cos
    · exact (radial h).mul dt.sin
    · exact (hasFDerivAt_apply 1 x).sub (hasFDerivAt_apply 2 x)
  have hr := radius_pos h
  have mat : LinearMap.toMatrix' (L : Momentum →ₗ[ℝ] Momentum) =
      !![-sin (angle x)*(2*π)*radius x, cos (angle x)*(2*x 2/radius x),
          cos (angle x)*(2*x 1/radius x);
         cos (angle x)*(2*π)*radius x, sin (angle x)*(2*x 2/radius x),
          sin (angle x)*(2*x 1/radius x);
         0, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [L,R,T,LinearMap.toMatrix'_apply] <;> ring_nf <;> simp
  refine ⟨by rw [dl.fderiv]; exact dl,?_⟩
  rw [dl.fderiv,ContinuousLinearMap.det,← LinearMap.det_toMatrix',mat,
    det _ _ _ _ _ hr,energy h,abs_of_pos]
  · ring
  · obtain ⟨⟨hu,hv⟩,_⟩ := (patch_iff _).mp h
    positivity

end
end Theory.MaxwellReadings.PhotonCone
