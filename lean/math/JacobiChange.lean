import math.JacobiBounds

/-!
# The change of variable in a Jacobi equation

For a change of time φ with positive derivative q, the functions
1/√q and φ/√q solve the same scalar equation. Their Wronskian is one.
The curvature is half the Schwarzian derivative of φ. Explicit bounds
on four derivatives give a sufficient condition for the permitted
curvature and its variation.
-/
namespace Theory.JacobiBounds
noncomputable section
set_option autoImplicit false
open Real Set UnsolvedTargets.MovingProbe

structure Curve where
  φ : ℝ → ℝ
  q : ℝ → ℝ
  u : ℝ → ℝ
  p : ℝ → ℝ
  j : ℝ → ℝ
  first : ∀ t, HasDerivAt φ (q t) t
  second : ∀ t, HasDerivAt q (u t) t
  third : ∀ t, HasDerivAt u (p t) t
  fourth : ∀ t, HasDerivAt p (j t) t

namespace Curve
variable (f : Curve) {t : ℝ}

def A (t : ℝ) := (√(f.q t))⁻¹
def B (t : ℝ) := f.φ t * f.A t
def v (t : ℝ) := (-(f.u t)/(2*f.q t))*f.A t
def w (t : ℝ) := f.q t*f.A t + f.φ t*f.v t
def K (t : ℝ) := f.p t/(2*f.q t) - 3*(f.u t)^2/(4*(f.q t)^2)
def slope (t : ℝ) :=
  f.j t/(2*f.q t) - 2*f.u t*f.p t/(f.q t)^2 + 3*(f.u t)^3/(2*(f.q t)^3)

theorem A_sq (hq : 0 < f.q t) : f.A t ^ 2 = (f.q t)⁻¹ := by
  rw [A,inv_pow,sq_sqrt hq.le]

theorem wronskian (hq : 0 < f.q t) : f.A t*f.w t - f.B t*f.v t = 1 := by
  rw [B,w]
  linear_combination f.q t*(f.A_sq hq) + mul_inv_cancel₀ hq.ne'

theorem dA (hq : 0 < f.q t) : HasDerivAt f.A (f.v t) t := by
  have a := ((f.second t).sqrt hq.ne').fun_inv (sqrt_pos.2 hq).ne'
  apply a.congr_deriv
  rw [v,A,sq_sqrt hq.le]
  field_simp

theorem dB (hq : 0 < f.q t) : HasDerivAt f.B (f.w t) t :=
  (f.first t).fun_mul (f.dA hq)

theorem dv (hq : 0 < f.q t) : HasDerivAt f.v (-(f.K t)*f.A t) t := by
  have z := (f.third t).fun_neg.fun_div ((f.second t).const_mul 2) (by positivity)
  apply (z.fun_mul (f.dA hq)).congr_deriv
  unfold K v
  field_simp
  ring

theorem dw (hq : 0 < f.q t) : HasDerivAt f.w (-(f.K t)*f.B t) t := by
  have l := (f.second t).fun_mul (f.dA hq)
  have r := (f.first t).fun_mul (f.dv hq)
  apply (l.fun_add r).congr_deriv
  unfold B v
  field_simp
  ring

theorem dK (hq : 0 < f.q t) : HasDerivAt f.K (f.slope t) t := by
  have l := (f.fourth t).fun_div ((f.second t).const_mul 2) (by positivity)
  have r := (((f.third t).fun_pow 2).const_mul 3).fun_div
    (((f.second t).fun_pow 2).const_mul 4) (by positivity)
  apply (l.fun_sub r).congr_deriv
  norm_num [slope]
  field_simp
  ring

structure Control (t : ℝ) : Prop where
  regular : 1/2 ≤ f.q t
  u : |f.u t| ≤ 1/10
  p : |f.p t| ≤ 1/10
  j : |f.j t| ≤ 1/2

variable {f}

theorem Control.pos (h : f.Control t) : 0 < f.q t := by linarith [h.regular]

theorem Control.magnitude (h : f.Control t) : |f.K t| ≤ 1 := by
  have hq := h.pos
  rw [K]
  refine (abs_sub _ _).trans ?_
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hq,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (show (0:ℝ)<2 by norm_num),abs_of_pos (show (0:ℝ)<4 by norm_num)]
  calc
    _ ≤ (1/10:ℝ)/(2*(1/2)) + 3*(1/10)^2/(4*(1/2)^2) := by
      gcongr <;> first | exact h.p | exact h.u | exact h.regular
    _ ≤ 1 := by norm_num

theorem Control.rate (h : f.Control t) : |f.slope t| ≤ 1 := by
  have hq := h.pos
  rw [slope]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_div,abs_mul,abs_pow,abs_of_pos hq,abs_of_pos (show (0:ℝ)<3 by norm_num),
    abs_of_pos (show (0:ℝ)<2 by norm_num)]
  calc
    _ ≤ (1/2:ℝ)/(2*(1/2)) + 2*(1/10)*(1/10)/(1/2)^2 +
        3*(1/10)^3/(2*(1/2)^3) := by
      gcongr <;> first | exact h.p | exact h.u | exact h.j | exact h.regular
    _ ≤ 1 := by norm_num

theorem lipschitz {h : ℝ} (c : ∀ s ∈ Icc 0 (2*h), f.Control s)
    {s : ℝ} (hs : s ∈ Icc 0 (2*h)) (ht : t ∈ Icc 0 (2*h)) :
    |f.K s - f.K t| ≤ |s-t| := by
  have k {x y} (a : x ∈ Icc 0 (2*h)) (b : y ∈ Icc 0 (2*h)) (e : x ≤ y) :
      |f.K y - f.K x| ≤ |y-x| := by
    have r (z : ℝ) (hz : z ∈ Icc x y) : f.Control z :=
      c z ⟨a.1.trans hz.1,hz.2.trans b.2⟩
    rw [abs_of_nonneg (sub_nonneg.mpr e)]
    simpa only [one_mul] using increment e (fun z hz => f.dK (r z hz).pos)
      (fun z hz => (r z hz).rate)
  rcases le_total t s with e|e
  · exact k ht hs e
  rw [abs_sub_comm,abs_sub_comm s t]
  exact k hs ht e

end Curve
end
end Theory.JacobiBounds
