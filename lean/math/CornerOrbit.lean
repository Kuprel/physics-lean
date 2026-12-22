import math.CornerHessian
import math.CornerSharp

/-!
# Sharp quadratic descent for a stationary three-branch envelope

The largest uniform rate of descent, as a supremum, is the negative
of the orbit curvature. A higher-order remainder may rule out equality.
-/
namespace Theory.SelfDualCorner
noncomputable section
set_option autoImplicit false
open Filter Topology

def envelope (f : ℂ → ℝ) (z : ℂ) : ℝ :=
  min (f z) (min (f (rotate z)) (f (rotate (rotate z))))

def rate (f : ℂ → ℝ) (c : ℝ) :=
  ∀ᶠ z in 𝓝 (0:ℂ), envelope f z ≤ f 0 - c*‖z‖^2

variable {f : ℂ → ℝ} {H : Hessian} {c : ℝ}

theorem Second.sufficient (d : Second f H) (s : fderiv ℝ f 0 = 0)
    (a : c < -curvature H) : rate f c := by
  have e := d.taylor (show 0 < -curvature H - c by linarith)
  filter_upwards [e,turn.eventually e,(turn.comp turn).eventually e] with z u v w
  simp only [Function.comp_apply,rotation_norm,s,zero_apply,sub_zero] at u v w
  rw [envelope,min_le_iff,min_le_iff]
  rcases quadratic_min H z with b|b|b
  · left; linarith only [b,(abs_le.mp u).2]
  · right; left; linarith only [b,(abs_le.mp v).2]
  right; right; linarith only [b,(abs_le.mp w).2]

theorem Second.ray_above (d : Second f H) (s : fderiv ℝ f 0 = 0)
    {z : ℂ} (a : -c < quadratic H z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, f 0 - c*t^2 < f (t • z) := by
  filter_upwards [self_mem_nhdsWithin,(d.ray z).eventually (lt_mem_nhds a)] with t p u
  have q : 0 < t := p
  change -c < _ / t^2 at u
  rw [s,zero_apply,mul_zero,sub_zero,lt_div_iff₀ (by positivity)] at u
  linarith

theorem Second.necessary (d : Second f H) (s : fderiv ℝ f 0 = 0)
    (b : rate f c) : c ≤ -curvature H := by
  by_contra! a
  obtain ⟨z,u,v,w,x⟩ := attained H
  have p : -c < curvature H := by linarith
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,h,r,i,j,k⟩ := (pos.and (((approach z).eventually b).and
      ((d.ray_above s (p.trans_le v)).and ((d.ray_above s (p.trans_eq w.symm)).and
        (d.ray_above s (p.trans_eq x.symm)))))).exists
  have y : 0 < t := h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos y,u,mul_one] at r
  apply (not_lt_of_ge r)
  rw [envelope,lt_min_iff,lt_min_iff]
  simp only [rotate,mul_smul_comm] at j k ⊢
  exact ⟨i,j,k⟩

theorem Second.descent_iff (d : Second f H) (s : fderiv ℝ f 0 = 0) :
    (∃ c : ℝ, 0 < c ∧ rate f c) ↔ curvature H < 0 := by
  constructor
  · rintro ⟨c,a,b⟩
    linarith only [a,d.necessary s b]
  intro a
  exact ⟨-curvature H/2,by linarith,d.sufficient s (by linarith)⟩

end
end Theory.SelfDualCorner
