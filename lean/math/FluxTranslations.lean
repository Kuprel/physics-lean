import math.DropletSymplectic
import math.FluxSequence

/-!
# The two translation modes of a centered circular hole

Use the oriented boundary-component sum for the reduced droplet
symplectic form. The outer contour runs counterclockwise, the inner
clockwise. Tangent vectors are translations of their centers with
the area of each component held fixed.
-/
namespace Theory.Droplet.Flux
noncomputable section
set_option autoImplicit false
open Real

/-- Rate of the squared distance to the old center at a point of
the moving circle. The inner contour has reversed angle and normal. -/
def normalRate (inner : Bool) (R : ℝ) (p : ℂ) (t : ℝ) :=
  let ε : ℝ := if inner then -1 else 1
  ε * deriv (fun u : ℝ =>
    ‖R • (Complex.mk (cos t) (ε * sin t)) + u • p‖^2) 0

def outsideMode (s : ℝ) (p : ℂ) := normalRate false (outer s) (shift s p)
def insideMode (s : ℝ) (p : ℂ) := normalRate true (√s) (spot s p)

def translationForm (N : ℕ) (s : ℝ) (p v : ℂ) :=
  Edge.form (Edge.planck N) (outsideMode s p) (outsideMode s v) +
    Edge.form (Edge.planck N) (insideMode s p) (insideMode s v)

theorem normal_deriv (a b p : ℂ) :
    HasDerivAt (fun u : ℝ => ‖a + u • p - b‖^2)
      (2*((a.re-b.re)*p.re+(a.im-b.im)*p.im)) 0 := by
  have d (r w c : ℝ) : HasDerivAt (fun t => (r + t*w - c)^2) (2*(r-c)*w) (0:ℝ) := by
    simpa using! ((((hasDerivAt_id' (0:ℝ)).mul_const w).const_add r).sub_const c).pow 2
  have e (u : ℝ) : ‖a + u • p - b‖^2 =
      (a.re+u*p.re-b.re)^2+(a.im+u*p.im-b.im)^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [pow_two]
  rw [funext e]
  apply ((d _ _ _).add (d _ _ _)).congr_deriv
  ring

theorem normal_eq (inner : Bool) (R : ℝ) (p : ℂ) :
    normalRate inner R p =
      Edge.wave 1 ((if inner then -1 else 1:ℝ)*R*p.re) (R*p.im) := by
  funext t
  let ε : ℝ := if inner then -1 else 1
  have a := normal_deriv (R • Complex.mk (cos t) (ε*sin t)) 0 p
  simp only [sub_zero] at a
  change ε * deriv _ 0 = _
  rw [a.deriv]
  cases inner <;> simp [ε,Edge.wave] <;> ring

theorem component_constraint (inner : Bool) (R : ℝ) (p : ℂ) :
    (∫ t in (0:ℝ)..2*π, normalRate inner R p t) = 0 := by
  rw [normal_eq]
  exact Edge.wave_mean one_pos _ _

variable {N : ℕ} {s : ℝ}

theorem outer_form (hn : 0 < N) (hs : 0 < s) (p v : ℂ) :
    Edge.form (Edge.planck N) (outsideMode s p) (outsideMode s v) =
      (N:ℝ)*s^2*(p.im*v.re-p.re*v.im) := by
  rw [outsideMode,outsideMode,normal_eq,normal_eq,Edge.on_plane hn one_pos]
  simp [shift]
  have := outer_pos hs.le
  field_simp

theorem inner_form (hn : 0 < N) (hs : 0 < s) (p v : ℂ) :
    Edge.form (Edge.planck N) (insideMode s p) (insideMode s v) =
      (N:ℝ)*s*(1+s)*(p.re*v.im-p.im*v.re) := by
  rw [insideMode,insideMode,normal_eq,normal_eq,Edge.on_plane hn one_pos]
  simp [spot]
  calc
    _ = (N:ℝ)*(√s)^2*outer s^2*(p.re*v.im-p.im*v.re) := by ring
    _ = _ := by rw [outer_sq hs.le,sq_sqrt hs.le]

theorem pullback (hn : 0 < N) (hs : 0 < s) (p v : ℂ) :
    translationForm N s p v = (N:ℝ)*s*(p.re*v.im-p.im*v.re) := by
  rw [translationForm,outer_form hn hs,inner_form hn hs]
  ring

theorem one_cell (hn : 0 < N) (p v : ℂ) :
    translationForm N (cell N) p v = p.re*v.im-p.im*v.re := by
  rw [pullback hn (cell_pos hn),cell,mul_inv_cancel₀ (by positivity),one_mul]

end
end Theory.Droplet.Flux
