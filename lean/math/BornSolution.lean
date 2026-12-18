import math.BornKernel

/-!
# The Lippmann–Schwinger equation at small coupling
-/
namespace Theory.SchrodingerMath.Born
open Complex MeasureTheory Filter Metric Scattering
open scoped Real Topology InnerProductSpace BoundedContinuousFunction
noncomputable section

/-- We solve for the compactly supported density u = v ψ. -/
def step (R : ℝ) (k : Three) (v : Field) (a : ℂ) (u : Field) :=
  v * plane k - a • (v * truncated (2*R) ‖k‖ u)

def size (R : ℝ) (v : Field) := ‖v‖ * mass (2*R)

theorem size_nonneg (R : ℝ) (v : Field) : 0 ≤ size R v :=
  mul_nonneg (norm_nonneg _) (mass_nonneg _)

variable {R : ℝ} {v : Field} {a : ℂ}

theorem interaction_le (R p : ℝ) (v u : Field) (a : ℂ) :
    ‖a • (v * truncated (2*R) p u)‖ ≤ ‖a‖ * size R v * ‖u‖ := by
  rw [norm_smul,size,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (truncated_le _ _ _) (norm_nonneg _))) (norm_nonneg _)

theorem contracting (ha : ‖a‖ * size R v ≤ 1/2) (k : Three) :
    ContractingWith (1/2) (step R k v a) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun u w => ?_⟩
  simp only [step,dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  rw [sub_sub_sub_cancel_left,← smul_sub,← mul_sub,truncated_sub]
  apply (interaction_le _ _ _ _ _).trans
  rw [norm_sub_rev w u]
  exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)

theorem incident_le (v : Field) (k : Three) : ‖v * plane k‖ ≤ ‖v‖ := by
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  rw [BoundedContinuousFunction.mul_apply,norm_mul,norm_plane,mul_one]
  exact v.norm_coe_le_norm x

theorem estimate {u : Field} {k : Three} (ha : ‖a‖ * size R v ≤ 1/2)
    (hu : Function.IsFixedPt (step R k v a) u) :
    ‖u - v * plane k‖ ≤ ‖a‖ * size R v * (2 * ‖v‖) := by
  have h : ‖u - v * plane k‖ ≤ ‖a‖ * size R v * ‖u‖ := by
    nth_rw 1 [← hu.eq]
    rw [step,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact interaction_le _ _ _ _ _
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (norm_nonneg _) (size_nonneg _ _))
  have h' := h.trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  linarith [norm_le_norm_sub_add u (v * plane k),incident_le v k]


def wave (a : ℂ) (k : Three) (u : Field) (x : Three) :=
  plane k x - a * outgoing ‖k‖ u x

def Solution (v : Field) (a : ℂ) (k : Three) (u : Field) :=
  ∀ x, u x = v x * wave a k u x

variable {u : Field} {k : Three}

theorem Solution.support (hu : Solution v a k u) (hv : HasCompactSupport (⇑v)) :
    HasCompactSupport (⇑u) := by
  rw [show ⇑u = fun x => v x * wave a k u x from funext hu]
  exact hv.mul_right

theorem step_apply {x : Three} (h : ∀ y, u y ≠ 0 → ‖y‖ < R)
    (hv : ∀ y, v y ≠ 0 → ‖y‖ < R) :
    step R k v a u x = v x * wave a k u x := by
  change v x * plane k x - a * (v x * localField (2*R) ‖k‖ u x) = _
  by_cases hx : v x = 0
  · simp [hx]
  rw [local_eq h ‖k‖ (by linarith [hv x hx]),wave]
  ring

theorem fixed_iff (hv : ∀ y, v y ≠ 0 → ‖y‖ < R) :
    Function.IsFixedPt (step R k v a) u ↔ Solution v a k u := by
  constructor
  · intro hu x
    have h : ∀ y, u y ≠ 0 → ‖y‖ < R := by
      intro y hy
      apply hv
      intro h
      apply hy
      rw [← hu.eq]
      simp [step,h]
    exact (congrArg (fun w : Field => w x) hu.eq.symm).trans (step_apply h hv)
  · intro hu
    ext x : 1
    refine (step_apply ?_ hv).trans (hu x).symm
    intro y hy
    rw [hu y] at hy
    exact hv y (left_ne_zero_of_mul hy)

/-- The cutoff only enters the proof. The solution and its uniqueness
refer to the integral over all of space. -/
theorem exists_solution (hv : ∀ x, v x ≠ 0 → ‖x‖ < R)
    (ha : ‖a‖ * size R v ≤ 1/2) (k : Three) :
    ∃ u : Field, Solution v a k u ∧ (∀ w, Solution v a k w → w = u) ∧
      ‖u - v * plane k‖ ≤ ‖a‖ * size R v * (2 * ‖v‖) := by
  have hc := contracting ha k
  refine ⟨_,(fixed_iff hv).mp hc.fixedPoint_isFixedPt,
    fun w hw => hc.fixedPoint_unique ((fixed_iff hv).mpr hw),
    estimate ha hc.fixedPoint_isFixedPt⟩



end
end Theory.SchrodingerMath.Born
