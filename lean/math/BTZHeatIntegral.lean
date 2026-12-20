import math.BTZReadings

/-!
# The heat integral on a rotating BTZ family

In the chart's mass and angular momentum units, subtract rotational
work and divide by the temperature fixed by a regular Euclidean circle.
No expression for the entropy enters the integrand. At the massless
endpoint we normalize the integrated entropy to zero.
-/
namespace Theory.BTZHeat
noncomputable section
set_option autoImplicit false
open Real BTZ BTZReadings MeasureTheory Set

def heat (L G : ℝ) (P Q T : ℝ → ℝ) (t : ℝ) :=
  (deriv (fun s => mass L G (P s) (Q s)) t -
    angularVelocity L (P t) (Q t) * deriv (fun s => spin L G (P s) (Q s)) t) / T t

def thermal (L G p q : ℝ) :=
  ∫ t in Ioc (0:ℝ) 1, heat L G (fun s => s*p) (fun s => s*q)
    (fun s => temperature L (s*p) (s*q)) t

variable {L G p q t v w : ℝ} {P Q T : ℝ → ℝ}

theorem differential (hL : 0 < L) (hG : 0 < G) (h : |Q t| < P t)
    (hP : HasDerivAt P v t) (hQ : HasDerivAt Q w t)
    (reg : regular L G (P t) (Q t) (T t)) :
    heat L G P Q T t = 2 * π * v / (4 * G) := by
  have hp := (abs_nonneg _).trans_lt h
  have hM := ((hP.pow 2).fun_add (hQ.pow 2)).div_const (8 * G * L ^ 2)
  have hJ := (hP.fun_mul hQ).div_const (4 * G * L)
  simp only [Pi.pow_apply] at hM
  rw [heat,div_eq_iff reg.1.ne',(regular_iff hL hG h _).mp reg]
  unfold mass spin
  rw [hM.deriv,hJ.deriv]
  unfold angularVelocity temperature surfaceGravity
  field_simp
  ring

theorem radial (hL : 0 < L) (hG : 0 < G) (h : |q| < p) (ht : 0 < t) :
    heat L G (fun s => s*p) (fun s => s*q)
      (fun s => temperature L (s*p) (s*q)) t = 2*π*p/(4*G) := by
  have a : |t*q| < t*p := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_lt_mul_of_pos_left h ht
  exact differential hL hG a (by simpa using (hasDerivAt_id' t).mul_const p)
    ((hasDerivAt_id' t).mul_const q) ((regular_iff hL hG a _).mpr rfl)

theorem circumference (hL : 0 < L) (hG : 0 < G) (h : |q| < p) :
    thermal L G p q = 2*π*p/(4*G) := by
  rw [thermal, setIntegral_congr_fun measurableSet_Ioc
    (g := fun _ => 2*π*p/(4*G)) (fun _ ht => radial hL hG h ht.1)]
  simp [Real.volume_real_Ioc]

end
end Theory.BTZHeat
