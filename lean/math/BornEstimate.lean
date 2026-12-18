import math.FarField

/-!
# Uniform quadratic remainder in the first Born approximation
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

variable {v u : Field} {a : ℂ} {k : Three} {R : ℝ}

theorem fourier_le (hv : ∀ x, v x ≠ 0 → ‖x‖ < R) (k' : Three) :
    ‖coefficient v k'‖ ≤ ‖v‖ * volume.real (ball (0:Three) R) := by
  unfold coefficient
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := ball (0:Three) R)]
  · apply norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
    intro x _
    rw [norm_mul,norm_plane,one_mul]
    exact v.norm_coe_le_norm _
  · intro x hx
    have h : v x = 0 := by
      by_contra h
      exact hx (mem_ball_zero_iff.mpr (hv _ h))
    rw [h,mul_zero]

theorem product (k k' x : Three) : plane (-k') x * plane k x = plane (k-k') x := by
  change exp (↑⟪-k',x⟫_ℝ * I) * exp (↑⟪k,x⟫_ℝ * I) = exp (↑⟪k-k',x⟫_ℝ * I)
  rw [← exp_add,inner_neg_left,inner_sub_left]
  push_cast
  ring_nf

def linearTerm (v : Field) (k k' : Three) := ∫ x, plane (k-k') x * v x

theorem split (hv : HasCompactSupport (⇑v)) (hu : Solution v a k u) (k' : Three) :
    coefficient u k' - linearTerm v k k' = coefficient (u - v * plane k) k' := by
  unfold coefficient linearTerm
  rw [← integral_sub]
  · refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.mul_apply,← product]
    ring
  · exact ((plane (-k')).continuous.mul u.continuous).integrable_of_hasCompactSupport
      (hu.support hv).mul_left
  · exact ((plane (k-k')).continuous.mul v.continuous).integrable_of_hasCompactSupport
      hv.mul_left

def bound (R b : ℝ) (v : Field) :=
  b^2 * size R v * (2 * ‖v‖) * volume.real (ball (0:Three) R)

theorem quadratic (hs : HasCompactSupport (⇑v))
    (hv : ∀ x, v x ≠ 0 → ‖x‖ < R) (hu : Solution v a k u)
    (he : ‖u - v * plane k‖ ≤ ‖a‖ * size R v * (2 * ‖v‖))
    {l b : ℝ} (ha : a = ↑(l*b)) (k' : Three) :
    ‖-a * coefficient u k' - -a * linearTerm v k k'‖ ≤ bound R b v * l^2 := by
  have hd : ∀ x, (u - v * plane k) x ≠ 0 → ‖x‖ < R := by
    intro x hx
    apply hv
    intro h
    apply hx
    rw [BoundedContinuousFunction.sub_apply,BoundedContinuousFunction.mul_apply,hu x,h]
    ring
  rw [← mul_sub,split hs hu,norm_mul,norm_neg]
  apply (mul_le_mul_of_nonneg_left ((fourier_le hd k').trans
    (mul_le_mul_of_nonneg_right he measureReal_nonneg)) (norm_nonneg a)).trans
  rw [ha,norm_real,Real.norm_eq_abs,bound]
  apply le_of_eq
  linear_combination size R v * (2 * ‖v‖) * volume.real (ball (0:Three) R) * sq_abs (l*b)


/-- One radius of convergence and one error constant for all wave
vectors and observation directions. -/
theorem uniform (hv : HasCompactSupport (⇑v)) (b : ℝ) :
    ∃ δ > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ l : ℝ, |l| < δ → ∀ k : Three, 0 < ‖k‖ →
      let a : ℂ := ↑(l*b)
      ∃ u : Field, Solution v a k u ∧ (∀ w, Solution v a k w → w = u) ∧
        ∀ k' : Three, ‖k'‖ = ‖k‖ →
          let f := -a * coefficient u k'
          Amplitude k (‖k‖⁻¹ • k') (wave a k u) f ∧
          ‖f - -a * linearTerm v k k'‖ ≤ C * l^2 := by
  obtain ⟨R,_,hR⟩ := radius hv
  have hn := size_nonneg R v
  refine ⟨(1/2) / (|b| * size R v + 1),by positivity,bound R b v,?_,?_⟩
  · exact mul_nonneg (by positivity) measureReal_nonneg
  intro l hl k hk a
  have ha : ‖a‖ * size R v ≤ 1/2 := by
    rw [lt_div_iff₀ (by positivity)] at hl
    unfold a
    rw [norm_real,Real.norm_eq_abs,abs_mul]
    linarith [abs_nonneg l]
  obtain ⟨u,hu,hw,he⟩ := exists_solution hR ha k
  refine ⟨u,hu,hw,fun k' hk' => ⟨?_,quadratic hv hR hu he rfl k'⟩⟩
  have h : ‖‖k‖⁻¹ • k'‖ = 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),hk',inv_mul_cancel₀ hk.ne']
  have hf := amplitude (hu.support hv) h a k
  rwa [smul_inv_smul₀ hk.ne'] at hf



end
end Theory.SchrodingerMath.Born
