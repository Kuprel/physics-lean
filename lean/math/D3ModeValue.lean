import math.D3Bound
import math.ChiralProfile

/-!
# The saturated harmonic along the rotating brane

At the AdS center the radial coordinate is one. At wrapped radius
r the unwrapped circle has squared radius 1−r². Evaluating the mode
formula there extends the separated expression to the coordinate
endpoint, without evaluating singular coordinate operators.
-/
namespace Theory.Giant
noncomputable section
set_option autoImplicit false
open KaluzaKlein AdSNormal

def orbitPoint (a t φ : ℝ) (x y : ThreePoint) : Point :=
  ((1,t,x),(1-a,t+φ,y))

theorem ground_radial (q : ℝ) (x : ThreePoint) (t : ℝ) :
    globalMode (0,0,0) q 0 (1,t,x) = AdSNormal.phase q t := by
  simp [globalMode,product,ground_three,deg3,mode,envelope,powers,zero_poly]

theorem first_harmonic (q : ℕ) (b t : ℝ) (y : ThreePoint) :
    five ((q:ℤ),(0,0,0),0) (b,t,y) = (b^((q:ℝ)/2):ℝ) * AdSNormal.phase (-(q:ℝ)) t := by
  simp [five,product,angular,deg3,ground_three,powers,zero_poly,turn]

theorem rotating_scalar (j : ℕ) (a t φ : ℝ) (x y : ThreePoint) :
    scalar (primary j) (orbitPoint a t φ x y) =
      ((1-a)^(((j+2:ℕ):ℝ)/2):ℝ) * AdSNormal.phase (-((j+2:ℕ):ℝ)) φ := by
  have e : dimension (primary j) = j+2 := by rw [dimension,primary_k]; rfl
  rw [scalar,wave,e]
  change globalMode (0,0,0) _ 0 (1,t,x) * five (↑(j+2:ℕ),(0,0,0),0) (1-a,t+φ,y) = _
  rw [ground_radial,first_harmonic,mul_left_comm]
  congr 1
  unfold AdSNormal.phase
  rw [← Complex.exp_add,Complex.ofReal_add,Complex.ofReal_neg]
  congr 1
  ring

theorem orbit_value (j : ℕ) (a t : ℝ) (x y : ThreePoint) (h : a ≤ 1) :
    scalar (primary j) (orbitPoint a t 0 x y) = (Real.sqrt ((1-a)^(j+2)):ℂ) := by
  rw [rotating_scalar,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (sub_nonneg.mpr h),
    div_eq_mul_inv]
  simp [AdSNormal.phase]

end
end Theory.Giant
