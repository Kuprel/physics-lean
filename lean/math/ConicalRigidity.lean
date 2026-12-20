import math.ConicalSolution

/-!
# The sphere scale is forced once the radial profile is given

Allow the angular scale K²/4 to vary independently of the radial
coefficient 1/L². The equations force K = L for positive K and L.
No relation of either parameter to Newton's constant enters.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real
open Schwarzschild (frame)
variable {L K P m b e a : ℝ}

theorem radial_function (L m e : ℝ) : isRadial frame (metricFunction L m e) := by
  intro i hi
  simp [metricFunction,profile,Derivation.leibniz,Derivation.leibniz_pow,
    standard.radius,standard.reciprocal,hi,fixed _ i]

theorem radial_strength (e : ℝ) : isRadial frame (strength e) := by
  intro i hi
  simp [strength,Derivation.leibniz,Derivation.leibniz_pow,standard.reciprocal,
    Schwarzschild.deriv_two,hi,fixed _ i]

theorem identify (hL : 0 < L) (hK : 0 < K)
    (h : metricFunction L m e = metricFunction K b a) :
    K = L ∧ b = m ∧ a^2 = e^2 := by
  have d (y : ℝ) (hy : 0 < y) : lapse L m e y = lapse K b a y := by
    obtain ⟨x,rfl⟩ := all_radii hy
    rw [←evaluate,←evaluate,h]
  have u := d 1 one_pos
  have v := d 2 (by norm_num)
  have w := d 3 (by norm_num)
  unfold lapse profile at u v w
  norm_num [mul_pow] at u v w
  have s : (L^2)⁻¹ = (K^2)⁻¹ := by linarith
  have f := (sq_eq_sq₀ hK.le hL.le).mp (inv_injective s.symm)
  exact ⟨f,by linarith,by linarith⟩

theorem rigidity (hL : 0 < L) (hK : 0 < K) :
    Spacetime K (metricFunction L m e) (strength e) P ↔
      K = L ∧ P^2 = 3*sectionScale L := by
  constructor
  · intro sol
    obtain ⟨mag,_,_,h,_⟩ :=
      (classification hK (radial_function L m e) (radial_strength e)).mp sol
    have k := (identify hL hK h).1
    exact ⟨k,by rwa [← k]⟩
  rintro ⟨rfl,h⟩
  exact solved hK h m e

theorem forced (hL : 0 < L) (m e : ℝ) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 ≤ p.2 ∧
      Spacetime p.1 (metricFunction L m e) (strength e) p.2 := by
  refine ⟨(L,magnetic L),⟨hL,sqrt_nonneg _,exists_solution hL m e⟩,?_⟩
  rintro ⟨x,y⟩ ⟨hx,hy,sol⟩
  obtain ⟨r,z⟩ := (rigidity hL hx).mp sol
  exact Prod.ext r (show y = √(3*sectionScale L) by rw [← z,Real.sqrt_sq hy])

end
end Theory.ThermalSphere
