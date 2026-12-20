import math.BMNDiagramGamma

/-!
# The normalized one-loop bubble for two shifted propagators
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Filter Topology Real BES

def logBlock (x y e : ℝ) :=
  logFactor (1+x+y) e + logFactor (-1-x) e + logFactor (-1-y) e -
    logFactor x e - logFactor y e - logFactor (-2-x-y) e

def normalized (x y e : ℝ) :=
  ((1-2*e)*exp (logBlock x y e - logBlock 0 0 e)) /
    ((1+x+y)*(1-(2+x+y)*e))

def coeff (x y : ℝ) := -2*((1+x)*(1+y)*(1+x+y)-1)*zetaSum 3

theorem normalized_log (x y : ℝ) :
    Cubic (fun e => logBlock x y e-logBlock 0 0 e) 0 0 0 (coeff x y) := by
  have c (a b : ℝ) := (((((logFactor_cubic (1+a+b)).plus (logFactor_cubic (-1-a))).plus
    (logFactor_cubic (-1-b))).minus (logFactor_cubic a)).minus
      (logFactor_cubic b)).minus (logFactor_cubic (-2-a-b))
  unfold logBlock coeff
  apply ((c x y).minus (c 0 0)).coeffs <;> ring

theorem normalized_exp (x y : ℝ) :
    Cubic (fun e => exp (logBlock x y e-logBlock 0 0 e)) 1 0 0 (coeff x y) :=
  (normalized_log x y).exponential

theorem normalized_cubic (x y : ℝ) (h : 0 < 1+x+y) :
    let s := 1+x+y
    Cubic (normalized x y) (1/s) ((s-1)/s) ((s^2-1)/s)
      (((s-1)*(s+1)^2+coeff x y)/s) := by
  have l (u : ℝ) : Cubic (fun e => 1-u*e) 1 (-u) 0 0 := by
    apply ((Cubic.const 1).minus (Cubic.variable_eq.scale u)).coeffs <;> ring
  unfold normalized
  apply ((l 2).times (normalized_exp x y)).divide
    ((l (2+x+y)).scale (1+x+y)) (by simpa using h.ne') <;> field_simp <;> ring

end
end Theory.PlaneWave.Diagram
