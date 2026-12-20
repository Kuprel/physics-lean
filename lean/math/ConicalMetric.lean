import math.ConicalSolution
import math.BTZBarrier

/-!
# Geometry of the spherical solution and its circle lift

At fixed P the two integration constants m and e control the energy
and electric flux. The quantities in this file are defined directly
from the four-dimensional metric. Restoring the unit reference circle
recovers the product of BTZ and a round sphere.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Matrix

def tensor (L m e r θ : ℝ) : Tensor ℝ :=
  metric r (lapse L m e r) (sectionScale L) (sin θ)

def interval (L m e r θ u w i j : ℝ) :=
  ![u,w,i,j] ⬝ᵥ (tensor L m e r θ *ᵥ ![u,w,i,j])

def polarBlock (L m e r θ : ℝ) :=
  (tensor L m e r θ).submatrix ![2,3] ![2,3]

def area (L m e r : ℝ) :=
  ∫ θ in (0:ℝ)..π, ∫ _ in (0:ℝ)..(2*π), √(polarBlock L m e r θ).det

def potential (e r : ℝ) := -e/r^2

variable {L G m M e J r θ p q : ℝ}

theorem line (L m e r θ u w i j : ℝ) :
    interval L m e r θ u w i j =
      r*(2*u*w-lapse L m e r*u^2 + sectionScale L*(i^2+sin θ^2*j^2)) := by
  simp [interval,tensor,metric,dotProduct,Matrix.mulVec,Fin.sum_univ_four]
  ring

theorem angular (hL : 0 < L) (hr : 0 < r) (m e θ : ℝ) :
    polarBlock L m e r θ =
      Schwarzschild.sphereBlock (√(r*sectionScale L)) (sin θ) := by
  have := positive_scale hL
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [polarBlock,tensor,metric,Schwarzschild.sphereBlock,sq_sqrt (by positivity :
      0 ≤ r*sectionScale L)]

theorem surface (hL : 0 < L) (hr : 0 < r) (m e : ℝ) :
    area L m e r = 4*π*sectionScale L*r := by
  have := positive_scale hL
  have eq : area L m e r = Schwarzschild.sphereArea (√(r*sectionScale L)) := by
    unfold area Schwarzschild.sphereArea
    simp_rw [angular hL hr]
  rw [eq,Schwarzschild.sphere_area,sq_sqrt (by positivity)]
  ring

theorem spacetime_metric (L m e : ℝ) (x : Fin 4 → ℝ) :
    (metric R (metricFunction L m e) (Schwarzschild.constFn (sectionScale L))
      Schwarzschild.sine).map (fun y : Fn => y.val x) =
      tensor L m e (R.val x) (Schwarzschild.polar.val x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tensor,metric,evaluate,Schwarzschild.constFn,Schwarzschild.sine_eq]

theorem dictionary (L G M J r : ℝ) :
    lapse L (8*G*M) (4*G*J) r = BTZ.lapse L G M J r := rfl

/-- The extra circle contributes a nonnegative square. Dropping it and
rescaling gives the metric whose field equations were checked above. -/
theorem lift (hr : 0 < r) (L G M J θ u w i j ω : ℝ) :
    interval L (8*G*M) (4*G*J) r θ u w i j / r +
      r^2*(ω + potential (4*G*J) r*u)^2 =
    BTZ.normSq L G M J r ![u,w/r,ω] + sectionScale L*(i^2+sin θ^2*j^2) := by
  rw [line,dictionary,BTZQuotient.cone _ _ _ _ _ _ _ hr,mul_div_cancel_left₀ _ hr.ne',
    potential]
  ring

theorem static (h : lapse L m e r ≠ 0) (u w i j : ℝ) :
    interval L m e r θ (u+w/lapse L m e r) w i j =
      r*(-lapse L m e r*u^2 + w^2/lapse L m e r +
        sectionScale L*(i^2+sin θ^2*j^2)) := by
  rw [line]
  field_simp
  ring

end
end Theory.ThermalSphere
