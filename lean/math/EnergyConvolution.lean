import math.EnergyGaussian

/-!
# Positivity of a single Gaussian integral

Two equal weights produce a Gaussian weight on the displacement.
The argument applies to signed real functions provided their
translation kernels are positive on finite combinations.
-/
namespace Theory.RadialEnergy
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

open Real WilsonForms

variable {a : ℝ} {F : Stage → ℝ} {M : ℝ}

theorem gaussian_swap (p : 0 < a) {G : Stage → ℝ} (i : Integrable G) :
    (∫ x, ∫ y, gauss a (x+(1/2:ℝ) • y) * G y) =
      (∫ x, gauss a x) * ∫ y, G y := by
  let H := fun z : Stage × Stage => gauss a (z.1+(1/2:ℝ) • z.2) * G z.2
  have c : Continuous (fun z : Stage × Stage => gauss a (z.1+(1/2:ℝ) • z.2)) :=
    by unfold gauss; fun_prop
  have h : AEStronglyMeasurable H (volume.prod volume) :=
    c.aestronglyMeasurable.mul i.aestronglyMeasurable.comp_snd
  have j : Integrable H (volume.prod volume) := by
    apply (integrable_prod_iff' h).2
    refine ⟨ae_of_all _ (fun y => (gaussian_shift p ((1/2:ℝ) • y)).mul_const (G y)),
      (i.norm.const_mul (∫ x, gauss a x)).congr ?_⟩
    filter_upwards with y
    simp only [H,norm_mul,fun x => Real.norm_of_nonneg (show 0 ≤ gauss a x from (exp_pos _).le),
      integral_mul_const,integral_add_right_eq_self]
  change (∫ x, ∫ y, H (x,y)) = _
  rw [← integral_prod H j,integral_prod_symm H j,← integral_const_mul]
  simp only [H,integral_mul_const,integral_add_right_eq_self]

theorem gaussian_nonneg (p : 0 < a) (c : Measurable F) (b : ∀ x, |F x| ≤ M)
    (e : ∀ x, F (-x) = F x) (d : ∀ v, 0 ≤ pair (fun x y => F (y-x)) v v) :
    0 ≤ ∫ x, gauss a x * F x := by
  have p₂ : 0 < 2*a := by positivity
  have p₄ : 0 < 4*a := by positivity
  have k := weight_nonneg (w:=gauss (2*a)) (ν:=volume)
    (by unfold gauss; fun_prop) (fun _ => (exp_pos _).le) (gaussian_pos p₂)
    (K:=fun x y => F (y-x)) (fun x => c.comp (measurable_id.sub_const x))
    (fun x y => by rw [← e (y-x),neg_sub]) d (fun _ _ => b _)
  simp_rw [change_variables] at k
  rw [gaussian_swap p₄ (gaussian_product p c b)] at k
  exact nonneg_of_mul_nonneg_right k (gaussian_pos p₄)

end
end Theory.RadialEnergy
