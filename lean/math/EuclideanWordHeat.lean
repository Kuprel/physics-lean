import math.EuclideanWordSpectrum
import math.HeatGenerator

/-!
# Strong continuity of fractional steps without a lower spectral cutoff
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace

/-- On negative times this is extended constantly. Only the nonnegative
part of the parameter is used as imaginary time. -/
def power (t : ℝ) : FunctionOnBand :=
  ⟨fun z => z.val ^ max t 0, continuous_subtype_val.rpow_const fun _ => Or.inr (le_max_right _ _)⟩

theorem power_zero : power 0 = 1 := by ext z; simp [power]
theorem power_one : power 1 = coord := by ext z; simp [power,coord]

theorem power_add {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    power (s+t) = power s * power t := by
  ext z
  simp only [power,ContinuousMap.coe_mk,ContinuousMap.mul_apply,
    max_eq_left hs,max_eq_left ht,max_eq_left (add_nonneg hs ht)]
  exact Real.rpow_add_of_nonneg z.property.1 hs ht

theorem power_bound (s : ℝ) : ‖power s‖ ≤ 1 := by
  apply (ContinuousMap.norm_le _ zero_le_one).mpr
  intro z
  rw [power,ContinuousMap.coe_mk,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg z.property.1 _)]
  exact Real.rpow_le_one z.property.1 z.property.2 (le_max_right _ _)

theorem weighted : Continuous (fun t => power t * coord) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have e : (Function.uncurry fun (t : ℝ) (z : Band) => (power t * coord) z) =
      fun p : ℝ × Band => p.2.val ^ (max p.1 0 + 1) := by
    funext p
    rw [Real.rpow_add_of_nonneg p.2.property.1 (le_max_right _ _) zero_le_one, Real.rpow_one]
    rfl
  rw [e]
  exact (continuous_subtype_val.comp continuous_snd).rpow
    ((continuous_fst.max continuous_const).add continuous_const)
    (fun p => Or.inr (add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one))

namespace Sample
variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M : Sample X H)

def fractional (t : ℝ) : H →L[ℂ] H := M.calculus (power t)

theorem unit_step : M.fractional 1 = M.T := by rw [fractional,power_one,M.identity]

theorem shrink (t : ℝ) (x : H) : ‖M.fractional t x‖ ≤ ‖x‖ :=
  ((M.fractional t).le_of_opNorm_le_of_le
    ((M.nonexpansive _).trans (power_bound t)) (le_refl _)).trans (one_mul _).le

theorem dist_shrink (t : ℝ) (x y : H) :
    dist (M.fractional t x) (M.fractional t y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact M.shrink _ _

theorem dense_continuous (x : H) : Continuous (fun t => M.fractional t (M.T x)) := by
  have h : Continuous (fun t => M.calculus (power t * coord) x) :=
    (M.continuous.comp weighted).clm_apply continuous_const
  simpa only [map_mul,mul_apply_eq_comp,M.identity,fractional] using h

theorem heat_fixed (t : ℝ) : M.fractional t M.Ω = M.Ω := by
  have e : M.T M.Ω = ((1 : Band) : ℝ) • M.Ω := by simp [M.fixed]
  rw [fractional,M.eigen e]
  simp [power]

variable {M}

/-- At t = 0, power functions need not converge uniformly down
to spectral value zero. One extra power removes this obstruction. -/
theorem strong (h : M.Cyclic) (x : H) : Continuous (fun t => M.fractional t x) := by
  rw [Metric.continuous_iff]
  intro t ε hε
  obtain ⟨v,hv⟩ := (dense h).exists_dist_lt x (show 0 < ε / 3 by positivity)
  obtain ⟨δ,hd,hh⟩ := Metric.continuous_iff.mp (M.dense_continuous v) t (ε/3) (by positivity)
  refine ⟨δ,hd,fun s hs => ?_⟩
  have k := dist_triangle4 (M.fractional s x) (M.fractional s (M.T v))
    (M.fractional t (M.T v)) (M.fractional t x)
  refine k.trans_lt ?_
  have j := M.dist_shrink t (M.T v) x
  rw [dist_comm (M.T v) x] at j
  linarith only [M.dist_shrink s x (M.T v),hv,hh s hs,j]

def heat (h : M.Cyclic) : HeatGenerator.Flow H where
  T := M.fractional
  zero x := by rw [fractional,power_zero,map_one,one_apply_eq_self]
  add s t hs ht x := by
    simp only [fractional,power_add hs ht,map_mul,mul_apply_eq_comp]
  symm s x y := (M.real_function (power s)).isSymmetric x y
  strong := strong h

end Sample

end
end Theory.EuclideanWord
