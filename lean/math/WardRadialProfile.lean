import math.WardRadialJet

/-!
# Radial coefficients of the trace and of one tensor entry

At squared separation u, let a be the longitudinal entry. Adding
squared spatial separation times b gives the time-time entry. Stress
conservation becomes a′ = 3b/2. The trace is 4a + 3ub.
-/
namespace Theory.WardRadial
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real JointShell
open scoped InnerProductSpace Classical

variable {a b f g : ℝ → ℝ} {p q r s t u v w : ℝ}

structure Law (a b : ℝ → ℝ) : Prop where
  conservation : ∀ u > 0, HasDerivAt a (3/2*b u) u
  smooth : ∀ u > 0, ContDiffAt ℝ 2 b u

def trace (a b : ℝ → ℝ) (u : ℝ) := 4*a u + 3*(u*b u)
def total (t : ℝ) (x : Vec) := (1+t)^2+‖x‖^2
def tensor (a b : ℝ → ℝ) (t : ℝ) (x : Vec) :=
  a (total t x) + ‖x‖^2 * b (total t x)
def scalar (a b : ℝ → ℝ) (t : ℝ) (x : Vec) := trace a b (total t x)

theorem total_pos (p : 0 < t) (x : Vec) : 0 < total t x := by
  unfold total
  positivity

theorem Law.transverse (h : Law a b) (p : 0 < u) :
    Jet b (deriv b u) (deriv (deriv b) u) u := by
  refine ⟨?_,((h.smooth u p).differentiableAt (by norm_num)).hasDerivAt,?_⟩
  · filter_upwards [lt_mem_nhds p] with y v using (h.smooth y v).differentiableAt (by norm_num)
  exact ((h.smooth u p).derivWithin (m:=1) (by norm_num)).differentiableAt_one.hasDerivAt

theorem Law.longitudinal (h : Law a b) (p : 0 < u) :
    Jet a (3/2*b u) (3/2*deriv b u) u := by
  refine ⟨?_,h.conservation _ p,?_⟩
  · filter_upwards [lt_mem_nhds p] with y v using (h.conservation y v).differentiableAt
  apply ((h.transverse p).first.const_mul (3/2)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds p] with y v using (h.conservation y v).deriv

theorem Law.traced (h : Law a b) (p : 0 < u) :
    Jet (trace a b) (9*b u + 3*u*deriv b u)
      (12*deriv b u + 3*u*deriv (deriv b) u) u := by
  have j := ((h.longitudinal p).scale 4).add (((affine u).mul (h.transverse p)).scale 3)
  unfold trace
  convert j using 1 <;> ring

theorem Jet.along (h : Jet f p q u) (c : ℝ) :
    Jet (fun s => f (line u c s)) (p*(2*c)) (q*(2*c)^2+p*2) 0 :=
  Jet.comp (g:=line u c) (t:=0) (by rw [line_zero]; exact h) (on_line _ _)

theorem time_total (t s : ℝ) (x : Vec) :
    total (t+s) x = line (total t x) (1+t) s := by
  unfold total line
  ring

theorem space_norm (s : ℝ) (x : Vec) (i : Fin 3) :
    ‖x + s • axis i‖^2 = line (‖x‖^2) (x i) s := by
  have e : ‖axis i‖ = 1 := by simp [axis]
  rw [line,norm_add_sq_real,real_inner_smul_right,coord,norm_smul,e,Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem space_total (t s : ℝ) (x : Vec) (i : Fin 3) :
    total t (x + s • axis i) = line (total t x) (x i) s := by
  rw [total,space_norm,total,line,line]
  ring

end
end Theory.WardRadial
