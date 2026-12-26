import math.EinsteinCovariant

/-!
# Differentiating the actual metric data

Restrict the fields of a smooth metric to a line through a normal
point. The metric and its inverse have zero derivative there. Their
next two slots have the actual second and third metric derivatives as
velocities. This identifies the tangent vector in the conservation test.
-/
namespace Theory.EinsteinGeometry.LorentzMetric
noncomputable section
open Curvature Matrix Realization
open Lovelock (Idx V Jet Array4 Matrix4 axis eta sign slice)

theorem line_derivative (f : F) (i : Idx) :
    HasDerivAt (fun t : ℝ => point (t • axis i) f) (atZero (D i f)) 0 := by
  have d : HasDerivAt (fun t : ℝ => t • axis i) (axis i) 0 := by
    simpa using! (hasDerivAt_id' (0 : ℝ)).smul_const (axis i)
  have h := ((smooth_differentiable f) ((0 : ℝ) • axis i)).hasFDerivAt.comp_hasDerivAt 0 d
  rw [zero_smul] at h
  exact h

theorem jet_derivative {f : ℝ → Jet} {x : Jet}
    (h : HasDerivAt (fun t => (f t).val) x.val 0) : HasDerivAt f x 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  exact tendsto_subtype_rng.mpr h.tendsto_slope_zero

variable {M : LorentzMetric}

theorem second_derivative (M : LorentzMetric) (i : Idx) :
    HasDerivAt (fun t : ℝ => jetAt M.patch (point (t • axis i)))
      (thirdAt M.patch atZero i) 0 := by
  apply jet_derivative
  refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b =>
    hasDerivAt_pi.mpr fun j => hasDerivAt_pi.mpr fun k => ?_
  dsimp only [jetAt,thirdAt]
  rw [M.standard]
  exact line_derivative _ _

variable (h : NormalAt M.patch atZero)
include h

theorem inverse_stationary (i a b : Idx) : atZero (D i (M.patch.inv a b)) = 0 := by
  have w := congrArg (fun B => atZero (B a b))
    (dMat_inverse _ _ _ _ M.patch.right M.patch.compatible i)
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,
    dMat_apply,map_sub,map_neg,map_sum,map_mul,h.connection_zero,mul_zero,zero_mul,
    Finset.sum_const_zero,neg_zero,sub_zero] at w
  rw [M.standard] at w
  exact w

theorem data_derivative (i : Idx) :
    HasDerivAt (fun t : ℝ => M.inputs (t • axis i))
      (0,0,slice (jetAt M.patch atZero) i,thirdAt M.patch atZero i) 0 := by
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_
    (M.second_derivative i)))
  · refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => ?_
    have d := line_derivative (M.patch.inv a b) i
    rw [inverse_stationary h] at d
    exact d
  · refine hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr fun b => ?_
    have d := line_derivative (M.patch.g a b) i
    have e := h.stationary i a b
    rw [M.standard] at e
    rw [e] at d
    exact d
  · refine hasDerivAt_pi.mpr fun c => hasDerivAt_pi.mpr fun a =>
      hasDerivAt_pi.mpr fun b => ?_
    have d := line_derivative (D c (M.patch.g a b)) i
    dsimp only [slice,jetAt]
    rw [M.standard,smoothD_commuting 4 c i]
    exact d

/-- At a normal point the covariant divergence of a symmetric tensor
is a sum of ordinary directional derivatives. -/
theorem divergence_center (S : FirstOrderAction.Mat 4 F) (hs : Sᵀ = S) (j : Idx) :
    atZero (M.patch.div S j) = ∑ i, sign i * atZero (D i (S j i)) := by
  have e (i : Idx) : S i j = S j i := congrArg (fun M => M j i) hs
  simp only [Patch.div,divergence,nablaLow,Matrix.sub_apply,Matrix.mul_apply,
    Matrix.transpose_apply,dMat_apply,map_sum,map_mul,map_sub,h.connection_zero,h.inverse,
    mul_zero,zero_mul,Finset.sum_const_zero,sub_zero,eta,ite_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,e]
  rw [M.standard]

end
end Theory.EinsteinGeometry.LorentzMetric
