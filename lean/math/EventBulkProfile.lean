import math.EventBulkWave

/-!
# A wave eigenfunction from each null column

A real power of a null linear functional solves a scalar wave equation
on the positive half of the quadric. The calculation differentiates
the projected gradient. No wave equation is assumed.
-/

namespace Theory.EventGeometry.Quadric
noncomputable section
open LinearMap Module Real Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {B : LinearMap.BilinForm ℝ V} (nd : B.Nondegenerate)
  {L : ℝ} {x q : V}

def power (B : LinearMap.BilinForm ℝ V) (q : V) (a : ℝ) (x : V) := (B q x)^a

theorem derivative (h : 0 < B q x) (a : ℝ) :
    HasFDerivAt (power B q a) ((a * (B q x)^(a-1)) • (B q).toContinuousLinearMap) x :=
  (B q).toContinuousLinearMap.hasFDerivAt.rpow_const (Or.inl h.ne')

theorem power_gradient (s : B.IsSymm) (h : 0 < B q x) (a L : ℝ) :
    gradient nd L (power B q a) x =
      (a*(B q x)^(a-1)) • q + (a/L^2 * (B q x)^a) • x := by
  have e : (B.toDual nd).symm ((B q).toContinuousLinearMap.toLinearMap) = q :=
    (B.toDual nd).symm_apply_apply q
  rw [gradient,(derivative h a).fderiv,ContinuousLinearMap.toLinearMap_smul,map_smul,e,
    map_smul,proj_apply,smul_add,smul_smul,s.eq x q,rpow_sub_one h.ne']
  congr 2
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  field_simp

theorem covariant_power (s : B.IsSymm) (hL : 0 < L) (g : B x x = -L^2)
    (h : 0 < B q x) (a : ℝ) :
    covariant B L (gradient nd L (power B q a)) x =
      (a*((a-1)*(B q x)^(a-1-1))) •
        (((B q).comp (proj B L x)).smulRight (proj B L x q)) +
      (a/L^2 * (B q x)^a) • proj B L x := by
  have k := (((derivative h (a-1)).const_mul a).smul_const q).add
    (((derivative h a).const_mul (a/L^2)).smul (hasFDerivAt_id (𝕜 := ℝ) x))
  have link : HasFDerivAt (gradient nd L (power B q a)) _ x :=
    k.congr_of_eventuallyEq (by
      have u : Continuous (B q) := (B q).continuous_of_finiteDimensional
      filter_upwards [u.continuousAt.eventually (lt_mem_nhds h)] with y hy
      exact power_gradient nd s hy a L)
  rw [covariant,link.fderiv]
  ext v
  simp only [LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    _root_.add_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,
    ContinuousLinearMap.id_apply,LinearMap.add_apply,LinearMap.smul_apply,
    LinearMap.smulRight_apply,power,smul_eq_mul,id_eq,map_add,map_smul,
    project_twice hL g,normal hL g,smul_zero,add_zero,smul_smul]
  congr 2

theorem eigen (s : B.IsSymm) (hL : 0 < L) (g : B x x = -L^2)
    (n : B q q = 0) (h : 0 < B q x) (Δ : ℝ) :
    wave nd L (power B q (-Δ)) x =
      Δ*(Δ-((finrank ℝ V:ℝ)-2))/L^2 * power B q (-Δ) x := by
  have u : B q (proj B L x q) = (B q x)^2/L^2 := by
    rw [proj_apply,map_add,n,map_smul,smul_eq_mul,s.eq x q]
    ring
  rw [wave,covariant_power nd s hL g h,map_add,map_smul,map_smul,trace_smulRight,
    trace_proj hL g,LinearMap.comp_apply,project_twice hL g,u,smul_eq_mul,smul_eq_mul,
    rpow_sub_one h.ne',rpow_sub_one h.ne',power]
  field_simp
  ring

end
end Theory.EventGeometry.Quadric
