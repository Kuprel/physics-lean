import math.DropletAffinePlane

/-!
# Centering the quadrupole on an invariant domain

Represent the three polynomial brackets exactly, with both lowering
operators killing the normalized disk vacuum. No norm of a raised
state is imposed. The centered operator subtracts the square of the
translation, the same subtraction as in the classical covariance.
-/
namespace Theory.Droplet.Affine
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace

variable {V H : Type*} [AddCommGroup V] [Module ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def relative (C R : Module.End ℂ V) : Module.End ℂ V := R - C*C

structure Quantization (N : ℕ) (j : V →ₗ[ℂ] H) (Ω : V)
    (A C L R E : Module.End ℂ V) : Prop where
  injective : Function.Injective j
  unit : ‖j Ω‖ = 1
  lower1 : A Ω = 0
  lower2 : L Ω = 0
  bottom : E Ω = (diskEnergy N:ℂ) • Ω
  adjoint1 : ∀ u v, ⟪j (C u),j v⟫_ℂ = ⟪j u,j (A v)⟫_ℂ
  adjoint2 : ∀ u v, ⟪j (R u),j v⟫_ℂ = ⟪j u,j (L v)⟫_ℂ
  dirac : ∃ r : Constants, Represents N r ∧
    A*C - C*A = r.translation • (1 : Module.End ℂ V) ∧
    A*R - R*A = r.cross • C ∧ L*R - R*L = r.shear • E

variable {N : ℕ} {j : V →ₗ[ℂ] H} {Ω : V} {A C L R E : Module.End ℂ V}

namespace Quantization
variable (h : Quantization N j Ω A C L R E)
include h

theorem brackets (hn : 0 < N) :
    A*C - C*A = 1 ∧ A*R - R*A = (2:ℂ) • C ∧ L*R - R*L = (4:ℂ) • E := by
  obtain ⟨r,t,b⟩ := h.dirac
  rw [t.unique hn] at b
  simpa only [one_smul] using b

theorem step (hn : 0 < N) (v : V) : A (C v) = v + C (A v) := by
  have b := DFunLike.congr_fun (h.brackets hn).1 v
  simp only [LinearMap.sub_apply,Module.End.mul_apply,Module.End.one_apply] at b
  exact sub_eq_iff_eq_add.mp b

theorem pair (hn : 0 < N) : A (C (C Ω)) = (2:ℂ) • C Ω := by
  rw [h.step hn,h.step hn,h.lower1,map_zero,add_zero,two_smul]

theorem mixed (hn : 0 < N) : A (R Ω) = (2:ℂ) • C Ω := by
  have b := DFunLike.congr_fun (h.brackets hn).2.1 Ω
  simpa only [LinearMap.sub_apply,Module.End.mul_apply,h.lower1,map_zero,sub_zero,
    LinearMap.smul_apply] using b

theorem centered (hn : 0 < N) : A (relative C R Ω) = 0 := by
  rw [relative,LinearMap.sub_apply,Module.End.mul_apply,map_sub,h.mixed hn,h.pair hn,sub_self]

theorem orthogonal {v : V} (p : A v = 0) : ⟪j (C (C Ω)),j v⟫_ℂ = 0 := by
  rw [h.adjoint1,p,map_zero,inner_zero_right]

theorem projection (hn : 0 < N) {v : V} (p : A v = 0) :
    ‖j (R Ω) - j v‖^2 =
      ‖j (C (C Ω))‖^2 + ‖j (relative C R Ω) - j v‖^2 := by
  have t := h.orthogonal (show A (relative C R Ω - v) = 0 by
    rw [map_sub,h.centered hn,p,sub_self])
  rw [map_sub] at t
  have e : j (R Ω) - j v = j (C (C Ω)) + (j (relative C R Ω) - j v) := by
    rw [relative,LinearMap.sub_apply,Module.End.mul_apply,map_sub]
    abel
  rw [e,norm_add_sq (𝕜 := ℂ),t]
  simp

theorem pair_norm (hn : 0 < N) : ‖j (C (C Ω))‖^2 = 2 := by
  have d := h.adjoint1 (C Ω) (C (C Ω))
  rw [h.pair hn,map_smul,inner_smul_right,h.adjoint1 Ω (C Ω),h.step hn,h.lower1,map_zero,
    add_zero,inner_self_eq_norm_sq_to_K,inner_self_eq_norm_sq_to_K,h.unit] at d
  change (‖j (C (C Ω))‖:ℂ)^2 = 2*((1:ℝ):ℂ)^2 at d
  norm_num at d
  exact_mod_cast d

theorem bare_norm (hn : 0 < N) : ‖j (R Ω)‖^2 = 2*(N:ℝ)^2 := by
  have b := DFunLike.congr_fun (h.brackets hn).2.2 Ω
  simp only [LinearMap.sub_apply,Module.End.mul_apply,h.lower2,map_zero,sub_zero,
    LinearMap.smul_apply,h.bottom,smul_smul,disk_value] at b
  have t := h.adjoint2 Ω (R Ω)
  rw [b,map_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,h.unit] at t
  change (‖j (R Ω)‖:ℂ)^2 = 4*Complex.ofReal ((N:ℝ)^2 / 2)*((1:ℝ):ℂ)^2 at t
  have e : (‖j (R Ω)‖:ℂ)^2 = 2*(N:ℂ)^2 := by
    rw [t]
    push_cast
    ring
  exact_mod_cast e

theorem relative_norm (hn : 0 < N) : ‖j (relative C R Ω)‖^2 = 2*((N:ℝ)^2-1) := by
  have b := h.projection hn (A.map_zero)
  rw [map_zero,sub_zero,sub_zero,h.pair_norm hn,h.bare_norm hn] at b
  linarith

end Quantization
end
end Theory.Droplet.Affine
