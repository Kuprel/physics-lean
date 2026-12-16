import FromAxioms.Raychaudhuri

/-!
# Actual energy flux for an approximate boost

Along a generator take the area density A, stress T, tangent v and the
restriction χ of a local boost. At the base point χ vanishes and has
slope −κv. No exact Killing field on a neighborhood is required. The
difference quotient extends over zero and gives an exact continuous
profile for the scalar heat integral. Its value at zero comes from T.
-/

namespace FromAxioms.BoostFlux
noncomputable section
open Filter Topology Matrix Horizon Raychaudhuri MeasureTheory

abbrev Vector := Fin 4 → ℝ
abbrev Form := Matrix (Fin 4) (Fin 4) ℝ

variable (A : ℝ → ℝ) (T : ℝ → Form) (v χ : ℝ → Vector) (κ : ℝ)

def integrand (t : ℝ) := A t * (χ t ⬝ᵥ (T t *ᵥ v t))

def energy (ε : ℝ) := ∫ t in (-ε)..0, integrand A T v χ t

def profile (t : ℝ) := integrand A T v (dslope χ 0) t / (-κ)

structure Approximation : Prop where
  zero : χ 0 = 0
  first : HasDerivAt χ ((-κ) • v 0) 0
  regular : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt χ t

variable {A T v χ κ}

theorem Approximation.continuous (h : Approximation v χ κ)
    (ha : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t)
    (ht : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt T t)
    (hv : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt v t) :
    ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt (profile A T v χ κ) t := by
  filter_upwards [ha,ht,hv,h.regular] with t a b c d
  have hd : ContinuousAt (dslope χ 0) t := by
    by_cases he : t = 0
    · subst t
      exact continuousAt_dslope_same.mpr h.first.differentiableAt
    exact (continuousAt_dslope_of_ne he).mpr d
  unfold profile integrand
  apply ContinuousAt.div_const
  apply a.mul
  simp only [dotProduct, mulVec]
  apply tendsto_finsetSum
  intro i _
  apply (continuousAt_pi.mp hd i).tendsto.mul
  apply tendsto_finsetSum
  intro j _
  have hb : ContinuousAt (fun r => T r i j) t :=
    ((continuous_id.matrix_elem i j).continuousAt).comp b
  exact hb.tendsto.mul (continuousAt_pi.mp c j).tendsto

theorem Approximation.initial (h : Approximation v χ κ) (hk : κ ≠ 0) (ha : A 0 = 1) :
    profile A T v χ κ 0 = quad (T 0) (v 0) := by
  rw [profile,integrand,dslope_same,h.first.deriv,smul_dotProduct,smul_eq_mul,ha,one_mul,
    mul_div_cancel_left₀ _ (neg_ne_zero.mpr hk)]
  rfl

theorem Approximation.heat_eq (h : Approximation v χ κ) (hk : κ ≠ 0) (ε : ℝ) :
    heat κ (profile A T v χ κ) ε = energy A T v χ ε := by
  rw [heat,energy,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have he := sub_smul_dslope χ 0 t
  rw [h.zero,sub_zero,sub_zero] at he
  unfold profile integrand
  rw [← he,smul_dotProduct,smul_eq_mul]
  field_simp

theorem Approximation.limit (h : Approximation v χ κ) (hk : κ ≠ 0) (ha : A 0 = 1)
    (ac : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt A t)
    (tc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt T t)
    (vc : ∀ᶠ t in 𝓝 (0 : ℝ), ContinuousAt v t) :
    Tendsto (fun ε => energy A T v χ ε / ε^2) (𝓝[>] 0) (𝓝 (κ * quad (T 0) (v 0) / 2)) := by
  simpa only [h.heat_eq hk,h.initial hk ha] using
    heat_limit κ _ (h.continuous ac tc vc)

/-- A finite-width error estimate. An error C t² in the current gives
an error at most C ε³ in the integrated heat. -/
theorem cubic {ε C F : ℝ} (he : 0 ≤ ε) (hc : 0 ≤ C)
    (hi : IntervalIntegrable (integrand A T v χ) volume (-ε) 0)
    (hb : ∀ t ∈ Set.Icc (-ε) 0, |integrand A T v χ t + κ * t * F| ≤ C * t^2) :
    |energy A T v χ ε - κ * F * ε^2 / 2| ≤ C * ε^3 := by
  have h0 : -ε ≤ 0 := neg_nonpos.mpr he
  have e : (∫ t in (-ε)..0, κ * t * F) = -(κ * F * ε^2 / 2) := by
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,integral_id]
    ring
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -ε) (b := 0)
    (f := fun t => integrand A T v χ t + κ*t*F) (C := C*ε^2) (by
      intro t ht
      rw [Set.uIoc_of_le h0] at ht
      rw [Real.norm_eq_abs]
      refine (hb t ⟨ht.1.le,ht.2⟩).trans (mul_le_mul_of_nonneg_left ?_ hc)
      exact sq_le_sq.mpr (by rw [abs_of_nonneg he,abs_le]; exact ⟨ht.1.le,ht.2.trans he⟩))
  rw [intervalIntegral.integral_add hi (by exact (continuous_const.mul continuous_id
    |>.mul continuous_const).intervalIntegrable _ _),e,Real.norm_eq_abs,zero_sub,neg_neg,
    abs_of_nonneg he,← sub_eq_add_neg] at h
  exact h.trans_eq (by ring)

end
end FromAxioms.BoostFlux
