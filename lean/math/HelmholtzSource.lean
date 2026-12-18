import math.HelmholtzKernel

/-!
# Green potentials of continuous compactly supported densities
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

open Laplacian SchwartzMap

def near (x : Three) := (ball (0:Three) 1).indicator (fun z => ‖z‖⁻¹) x

variable {u : Field}

theorem near_integrable (hu : HasCompactSupport (⇑u)) :
    Integrable (fun z : Three × Three => near (z.1-z.2) * ‖u z.2‖) (volume.prod volume) := by
  have hn : Integrable near := (locally 1).integrable_indicator measurableSet_ball
  have hm : Measurable near := Measurable.indicator (by fun_prop) measurableSet_ball
  have hm' : Measurable (fun z : Three × Three => near (z.1-z.2)) :=
    hm.comp (measurable_fst.sub measurable_snd)
  refine (integrable_prod_iff' (hm'.mul
    (u.continuous.measurable.comp measurable_snd).norm).aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact .of_forall fun y => (hn.comp_sub_right y).mul_const ‖u y‖
  · change Integrable (fun y => ∫ x, ‖near (x-y) * ‖u y‖‖)
    simp only [norm_mul,norm_norm,integral_mul_const,
      integral_sub_right_eq_self (fun x => ‖near x‖)]
    exact (u.continuous.integrable_of_hasCompactSupport hu).norm.const_mul _

theorem joint (hu : HasCompactSupport (⇑u)) (p : ℝ) (φ : Test) :
    Integrable (fun z : Three × Three => green p (z.1-z.2) * u z.2 * φ z.1)
      (volume.prod volume) := by
  have hi := (near_integrable hu).mul_const (SchwartzMap.seminorm ℝ 0 0 φ)
  have hj := (φ.integrable (μ := volume)).norm.mul_prod
    (u.continuous.integrable_of_hasCompactSupport (μ := volume) hu).norm
  refine (hi.add hj).mono' (by unfold green; fun_prop) ?_
  filter_upwards with z
  change _ ≤ near (z.1-z.2) * ‖u z.2‖ * SchwartzMap.seminorm ℝ 0 0 φ + ‖φ z.1‖ * ‖u z.2‖
  rw [norm_mul,norm_mul,norm_green]
  by_cases h : z.1-z.2 ∈ ball (0:Three) 1
  · rw [near,Set.indicator_of_mem h]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℝ _) (by positivity)) (by positivity)
  · have hh : 1 ≤ ‖z.1-z.2‖ := not_lt.mp (mt mem_ball_zero_iff.mpr h)
    rw [near,Set.indicator_of_notMem h,zero_mul,zero_mul,zero_add,mul_comm ‖φ z.1‖]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hh)) (norm_nonneg _)

theorem shift (φ : Test) (y x : Three) :
    (-(Δ (φ.compSubConstCLM ℂ (-y)))) x = (-(Δ φ)) (x+y) := by
  simp only [neg_apply,laplacian_apply,InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  change -∑ i, (iteratedFDeriv ℝ 2 (fun z => φ (z - -y)) x)
    ![(stdOrthonormalBasis ℝ Three) i,(stdOrthonormalBasis ℝ Three) i] = _
  rw [iteratedFDeriv_comp_sub,sub_neg_eq_add]


theorem tested (hu : HasCompactSupport (⇑u)) (p : ℝ) (φ : Test) :
    Integrable (fun x => outgoing p u x * φ x) := by
  simpa only [outgoing,integral_mul_const] using (joint hu p φ).integral_prod_left

def translated (p : ℝ) (φ : Test) (y : Three) := ∫ x, green p x * φ (x+y)

theorem translate_pair (p : ℝ) (φ : Test) (u : Field) (y : Three) :
    (∫ x, green p (x-y) * u y * φ x) = u y * translated p φ y := by
  rw [← integral_add_right_eq_self (fun x => green p (x-y) * u y * φ x) y,
    translated,← integral_const_mul]
  simp only [add_sub_cancel_right,mul_left_comm,mul_comm]

theorem swap (hu : HasCompactSupport (⇑u)) (p : ℝ) (φ : Test) :
    (∫ x, outgoing p u x * φ x) = ∫ y, u y * translated p φ y := by
  simp only [outgoing,← integral_mul_const]
  rw [integral_integral_swap (joint hu p φ)]
  simp only [translate_pair]

theorem source (hu : HasCompactSupport (⇑u)) (p : ℝ) (φ : Test) :
    (∫ x, outgoing p u x * (-(Δ φ)) x) - (p:ℂ)^2 * (∫ x, outgoing p u x * φ x) =
      (4*π:ℝ) * ∫ y, u y * φ y := by
  have hi (g : Test) : Integrable (fun y => u y * translated p g y) := by
    simpa only [translate_pair] using (joint hu p g).integral_prod_right
  rw [swap hu,swap hu,← integral_const_mul,← integral_sub (hi _) ((hi _).const_mul _),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have h := helmholtz (φ.compSubConstCLM ℂ (-y)) p
  simp only [shift,compSubConstCLM_apply,sub_neg_eq_add,zero_add] at h
  dsimp only [translated]
  linear_combination u y * h



end
end Theory.SchrodingerMath.Born
