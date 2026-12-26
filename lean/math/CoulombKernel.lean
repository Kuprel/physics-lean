import Mathlib
import math.Irreducible

/-! # Coulomb integrals for square- and fourth-power integrable orbitals

The local part of 1/|x-y| is square integrable in three dimensions and
the far part is bounded. The estimates below control the actual product
measure integral, including cross terms of the exchange form.
-/
namespace Theory.CoulombKernel
open MeasureTheory Set Metric
open scoped ComplexConjugate
noncomputable section

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Two := X × X
def weight (p : Two) := ‖p.2 - p.1‖⁻¹
def near (x : X) := (ball (0:X) 1).indicator (fun y => (‖y‖⁻¹)^2) x

theorem near_int : Integrable near := by
  apply (integrable_indicator_iff measurableSet_ball).mpr
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2)
    (by simp [X]) (by norm_num [X]) ?_ ?_
  · filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _),one_mul,
      Real.rpow_neg (norm_nonneg _), Real.rpow_two,inv_pow]
  · fun_prop

theorem dominate (x y : X) {u : ℝ} (hu : 0 ≤ u) :
    weight (x,y) * u ≤ u + near (y-x) + u^2 := by
  unfold weight near
  by_cases h : y-x ∈ ball (0:X) 1
  · rw [Set.indicator_of_mem h]
    nlinarith [sq_nonneg (‖y-x‖⁻¹ - u)]
  · rw [Set.indicator_of_notMem h]
    have he := inv_le_one_of_one_le₀ (not_lt.mp (mt mem_ball_zero_iff.mpr h))
    exact (mul_le_of_le_one_left hu he).trans (by nlinarith)

structure Density (f : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ f x
  meas : Measurable f
  int : Integrable f
  square : Integrable (fun x => f x ^ 2)

theorem direct {f g : X → ℝ} (hf : Density f) (hg : Density g) :
    Integrable (fun p : Two => weight p * (f p.1 * g p.2)) (volume.prod volume) := by
  have hw : Measurable weight := by unfold weight; fun_prop
  have hm := (hw.mul ((hf.meas.comp measurable_fst).mul
    (hg.meas.comp measurable_snd))).stronglyMeasurable
  let G := fun p : Two => weight p * (f p.1 * g p.2)
  let C := (∫ y, g y) + (∫ y, near y) + (∫ y, g y ^ 2)
  have pos (p : Two) : 0 ≤ G p :=
    mul_nonneg (by unfold weight;positivity) (mul_nonneg (hf.pos _) (hg.pos _))
  have H (x : X) : Integrable (fun y => G (x,y)) ∧ (∫ y, G (x,y)) ≤ f x * C := by
    have ht := near_int.comp_sub_right x
    have h := ((hg.int.fun_add ht).fun_add hg.square).const_mul (f x)
    have le (y : X) : G (x,y) ≤ f x * (g y + near (y-x) + g y ^ 2) := by
      unfold G
      dsimp only
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (dominate x y (hg.pos y)) (hf.pos _)
    have hi : Integrable (fun y => G (x,y)) := by
      refine h.mono' (hm.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
      filter_upwards with y
      rw [Real.norm_of_nonneg (pos _)]
      exact le y
    refine ⟨hi,(integral_mono hi h le).trans_eq ?_⟩
    rw [integral_const_mul,integral_add (hg.int.fun_add ht) hg.square,
      integral_add hg.int ht,integral_sub_right_eq_self]
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun x => (H x).1,?_⟩
  have meas : StronglyMeasurable (fun x => ∫ y, ‖G (x,y)‖) :=
    StronglyMeasurable.integral_prod_right (f := fun x y => ‖G (x,y)‖) hm.norm
  refine (hf.int.mul_const C).mono' meas.aestronglyMeasurable ?_
  filter_upwards with x
  change ‖∫ y, ‖G (x,y)‖‖ ≤ _
  simp only [Real.norm_of_nonneg (pos _)]
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => pos _))]
  exact (H x).2

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- Orbitals as functions with a chosen linear system of representatives.
The L² scalar product is imposed when applying the variational theorem. -/
structure Orbitals (H : Type*) [AddCommGroup H] [Module ℂ H] where
  φ : H →ₗ[ℂ] (X → ℂ)
  meas : ∀ u, Measurable (φ u)
  two : ∀ u, Integrable (fun x => ‖φ u x‖^2)
  four : ∀ u, Integrable (fun x => ‖φ u x‖^4)

namespace Orbitals
variable (P : Orbitals H)

theorem dens (u : H) : Density (fun x => ‖P.φ u x‖^2) :=
  ⟨fun _ => sq_nonneg _,(P.meas u).norm.pow_const 2,P.two u,by
    simpa only [← pow_mul] using P.four u⟩

def product (u v : H) (p : Two) := P.φ u p.1 * P.φ v p.2

theorem four_point (a b c d : H) : Integrable
    (fun p => (weight p : ℂ) * (conj (P.product a b p) * P.product c d p))
    (volume.prod volume) := by
  have h (u v : H) : Integrable (fun p => weight p * ‖P.product u v p‖^2)
      (volume.prod volume) := by
    simpa only [product,norm_mul,mul_pow] using direct (P.dens u) (P.dens v)
  have hm (u v : H) : Measurable (P.product u v) :=
    ((P.meas u).comp measurable_fst).mul ((P.meas v).comp measurable_snd)
  have hw : Measurable weight := by unfold weight; fun_prop
  refine ((h a b).add (h c d)).mono' (by fun_prop) ?_
  filter_upwards with p
  have hp : 0 ≤ weight p := by unfold weight; positivity
  simp only [Pi.add_apply,norm_mul,Complex.norm_conj,Complex.norm_real,
    Real.norm_of_nonneg hp, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖P.product a b p‖ -
    ‖P.product c d p‖)]) hp

end Orbitals
end
end Theory.CoulombKernel
