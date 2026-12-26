import math.HeightJet

/-!
# First variation of an emission at finite measurement height

The expansion variable is the inverse square of the height in
oscillator coordinates. We take the first variation of the actual
bounded instrument between arbitrary polynomial states.
-/
namespace Theory.Giant.Sea.Height
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Droplet.Multipole Filter Topology
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Real

variable {N : ℕ}

theorem radial (k : ℕ) (z : ℂ) :
    Tendsto (fun y : ℝ => y^2 * (damping k y z - 1)) atTop
      (𝓝 (-((k:ℝ)+2) * ‖z‖^2)) := by
  have h : HasDerivAt (fun t : ℝ => ((‖z‖^2*t+1)⁻¹)^(k+2))
      (-((k:ℝ)+2)*‖z‖^2) 0 := by
    have a := (((hasDerivAt_id' (0:ℝ)).const_mul (‖z‖^2)).add_const 1).inv (by simp)
    apply (a.pow (k+2)).congr_deriv
    simp
    ring
  have a : Tendsto (fun y : ℝ => (y^2)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop (by decide : 2 ≠ 0)),?_⟩
    filter_upwards [eventually_gt_atTop 0] with y hy
    exact inv_pos.mpr (by positivity : 0 < y^2)
  apply (h.tendsto_slope_zero_right.comp a).congr'
  filter_upwards [eventually_gt_atTop 0] with y hy
  simp only [Function.comp_apply,zero_add,mul_zero,inv_one,one_pow,smul_eq_mul,inv_inv]
  rw [damping,show (‖z‖^2*(y^2)⁻¹+1)⁻¹ = y^2/(‖z‖^2+y^2) by
    rw [inv_eq_one_div,← div_eq_mul_inv,div_add_one (by positivity : y^2 ≠ 0),div_div_eq_mul_div]
    ring]

theorem pointwise (k : ℕ) (z a : ℂ) :
    Tendsto (fun y : ℝ => (y:ℂ)^2 *
      (orient false (window k y z)*a - orient false (z^k)*a)) atTop
      (𝓝 (-((k:ℂ)+2) * (conj z^(k+1) * z^1 * a))) := by
  have t := (Complex.continuous_ofReal.continuousAt.tendsto.comp (radial k z)).mul_const
    (conj z ^ k * a)
  simp only [Function.comp_apply,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,
    Complex.ofReal_one,Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_natCast,
    Complex.ofReal_ofNat] at t
  rw [show (‖z‖:ℂ)^2 = conj z*z by
    rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]] at t
  convert t using 1
  · ext y : 1
    simp only [orient,Bool.false_eq_true,ite_false,window,map_mul,map_pow,Complex.conj_ofReal]
    ring
  · congr 1
    ring


theorem variation (p q : relative N) (k : ℕ) :
    Tendsto (fun y : ℝ => ∫ z, (y:ℂ)^2 *
      (orient false (window k y z)*particleSymbol p q z -
        orient false (z^k)*particleSymbol p q z)) atTop
      (𝓝 (∫ z : ℂ, -((k:ℂ)+2) * (conj z^(k+1) * z^1 * particleSymbol p q z))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun z : ℂ => ((k:ℝ)+2)*‖orient false (z^(k+2))*particleSymbol p q z‖) ?_ ?_
    ((integrable_power p q (k+2) false).norm.const_mul _) (ae_of_all _ fun z => pointwise k z _)
  · filter_upwards [eventually_gt_atTop 0] with y hy
    exact (((integrable_window p q k false hy).sub
      (integrable_power p q k false)).const_mul _).aestronglyMeasurable
  filter_upwards [eventually_gt_atTop 0] with y hy
  refine ae_of_all _ fun z => ?_
  rw [← sub_mul,orient_sub,norm_mul,norm_mul,norm_mul,orient_norm,orient_norm,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,norm_pow]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (window_error k hy z) (norm_nonneg _)) (sq_nonneg y))
  unfold loss
  exact le_of_eq (by field_simp)

variable [NeZero N]

def correction (k : ℕ) (p q : relative N) :=
  ⟪embed (orbital p),embed (jet N (k+1) (orbital q))⟫_ℂ

theorem first (p q : relative N) (k : ℕ) :
    Tendsto (fun y : ℝ => (y:ℂ)^2 *
      (⟪particleVector N p,mode N k false y (particleVector N q)⟫_ℂ -
       ⟪particleVector N p,particleVector N (erase k q)⟫_ℂ)) atTop
      (𝓝 (-((k:ℂ)+2) * correction k p q)) := by
  have a := (variation p q k).div_const (π:ℂ)
  have b : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [integral_const_mul,particleSymbol,Husimi.mixed_moment] at a
  simp only [pow_one,Slater.powers_adjoint] at a
  unfold correction
  rw [jet_apply,map_sum,inner_sum]
  rw [← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ b] at a
  apply a.congr'
  · filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [← show particleSymbol p q = Husimi.symbol (orbital p) (orbital q) from rfl]
    rw [integral_const_mul,integral_sub (integrable_window p q k false hy)
      (integrable_power p q k false),← mode_pair p q k false hy,← move_pair p q k false,
      Droplet.Multipole.move,ite_eq_right (by decide : ¬false = true)]
    field_simp

end
end Theory.Giant.Sea.Height
