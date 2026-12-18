import math.AdSFlows
import math.Raychaudhuri

/-!
# The ingoing vacuum patch inside the determinant-one group
-/
namespace Theory.AdSGlobal
open Matrix
open scoped Matrix.Norms.Operator Topology
noncomputable section

abbrev Point := Fin 3 → ℝ

def plus (p : Point) := p 0 + p 2
def minus (p : Point) := p 0 - p 2
def radial (p : Point) := Real.exp (p 1)

def chartMatrix (r u v : ℝ) : Mat := !![r*u+1,r*u*v+u+v; r,r*v+1]

theorem chart_det (r u v : ℝ) : (chartMatrix r u v).det = 1 := by
  simp [chartMatrix,det_fin_two]
  ring

def patch (p : Point) : SL :=
  ⟨chartMatrix (radial p) (plus p) (minus p),chart_det _ _ _⟩

theorem range_patch : Set.range patch = {x : SL | 0 < x.val 1 0} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    exact Real.exp_pos _
  · intro h
    change 0 < x.val 1 0 at h
    let a := (x.val 0 0 - 1)/x.val 1 0
    let b := (x.val 1 1 - 1)/x.val 1 0
    let p : Point := ![(a+b)/2,Real.log (x.val 1 0),(a-b)/2]
    have u : plus p = a := by simp [plus,p]; ring
    have v : minus p = b := by simp [minus,p]; ring
    have r : radial p = x.val 1 0 := Real.exp_log h
    refine ⟨p,Subtype.ext ?_⟩
    change chartMatrix (radial p) (plus p) (minus p) = _
    rw [u,v,r]
    have d := x.2
    rw [det_fin_two] at d
    ext i j
    fin_cases i <;> fin_cases j <;> simp [chartMatrix,a,b] <;> field_simp <;> grind

theorem injective : Function.Injective patch := by
  intro p q e
  have h : chartMatrix (radial p) (plus p) (minus p) =
      chartMatrix (radial q) (plus q) (minus q) := congrArg Subtype.val e
  have r : radial p = radial q := congrArg (fun m : Mat => m 1 0) h
  rw [r] at h
  have nz : radial q ≠ 0 := (Real.exp_pos _).ne'
  have u : plus p = plus q := mul_left_cancel₀ nz (add_right_cancel
    (congrArg (fun m : Mat => m 0 0) h))
  have v : minus p = minus q := mul_left_cancel₀ nz (add_right_cancel
    (congrArg (fun m : Mat => m 1 1) h))
  unfold plus at u
  unfold minus at v
  funext i
  fin_cases i
  · change p 0 = q 0; linarith
  · exact Real.exp_injective r
  · change p 2 = q 2; linarith

def velocity (r u v w a b : ℝ) : Mat :=
  !![r*w*u+r*a,r*w*u*v+r*a*v+r*u*b+a+b; r*w,r*w*v+r*b]

def push (p v : Point) :=
  velocity (radial p) (plus p) (minus p) (v 1) (plus v) (minus v)

theorem patch_derivative (p v : Point) :
    HasDerivAt (fun t : ℝ => (patch (p+t • v)).val) (push p v) 0 := by
  have d (i : Fin 3) : HasDerivAt (fun t : ℝ => (p+t • v) i) (v i) 0 := by
    simpa using! (((hasDerivAt_id' (0:ℝ)).mul_const (v i)).const_add (p i))
  have r : HasDerivAt (fun t : ℝ => radial (p+t • v)) (radial p * v 1) 0 := by
    simpa [radial] using! (d 1).exp
  have u : HasDerivAt (fun t : ℝ => plus (p+t • v)) (plus v) 0 := (d 0).add (d 2)
  have w : HasDerivAt (fun t : ℝ => minus (p+t • v)) (minus v) 0 := (d 0).sub (d 2)
  rw [Raychaudhuri.hasDerivAt_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa only [zero_smul,add_zero] using! (r.fun_mul u).add_const 1
  · refine ((((r.fun_mul u).fun_mul w).add u).add w).congr_deriv ?_
    simp [push,velocity]
    ring
  · exact r
  · simpa only [zero_smul,add_zero] using! (r.fun_mul w).add_const 1

theorem chart_metric (p v : Point) :
    -(push p v).det = -(radial p)^2 * (v 0)^2 + 2 * radial p * v 0 * v 1 +
      (radial p)^2 * (v 2)^2 := by
  simp [push,velocity,plus,minus,det_fin_two]
  ring


end
end Theory.AdSGlobal
