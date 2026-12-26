import math.MassiveScalar

/-!
# The charged massive scalar at spacelike separation

Work in an equal-time frame with the separation along the third axis.
The same L² space and charged field operators as in `ScalarField` suffice.
We cut the individual positive-energy profiles down to the massive shell
before computing their two vacuum orderings. The pointwise functions used
for the locality test are extended by zero outside the spacelike region.
No timelike boundary value or value on the cone is asserted here.
-/

namespace Theory.MassiveScalar
noncomputable section
open MeasureTheory Set Filter Topology SpectralBoost SpinStatistics PremiseLinks MassiveModes
open scoped InnerProductSpace ComplexConjugate

variable {ε : ℝ}

def normFactor : ℂ := 4 * (Real.pi : ℂ)^2

def radial (m r : ℝ) : ℂ := (mass (spectrum m) r : ℂ) / normFactor

theorem boundary (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun ε => LocalSpin.W (spectrum m) ε r / normFactor)
      (𝓝[>] 0) (𝓝 (radial m |r|)) := by
  simpa [radial] using (LocalSpin.boundary (spectrum m) hr).div_const normFactor

def D (m : ℝ) (x : Event) :=
  if 0 < interval x then radial m (Real.sqrt (interval x)) else 0

theorem nonzero (m : ℝ) {x : Event} (hx : 0 < interval x) : D m x ≠ 0 := by
  rw [D, ite_eq_left hx, radial]
  apply div_ne_zero (Complex.ofReal_ne_zero.mpr (positive m (Real.sqrt_pos.mpr hx)).ne')
  unfold normFactor
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem invariant (m : ℝ) (Λ : SpinFrame.Frame) (hΛ : IsFrameChange Λ) (x : Event) :
    D m (Λ.mulVec x) = D m x := by simp only [D, frame_change_keeps_interval Λ hΛ]

theorem even (m : ℝ) (x : Event) : D m (-x) = D m x := by simp only [D,interval_neg]

theorem limit (m : ℝ) (κ lam : ℂ) (ζ : ℝ) {x : Event} (hx : 0 < interval x) :
    Tendsto (regulated m κ lam ζ x) (𝓝[>] 0)
      (𝓝 (((‖κ‖ ^ 2 : ℝ) : ℂ) * D m x + ((ζ * ‖lam‖ ^ 2 : ℝ) : ℂ) * D m (-x))) := by
  have hr := Real.sqrt_pos.mpr hx
  have h₁ := boundary m (neg_ne_zero.mpr hr.ne')
  have h₂ := boundary m hr.ne'
  rw [abs_neg,abs_of_pos hr] at h₁
  rw [abs_of_pos hr] at h₂
  rw [even, D, ite_eq_left hx]
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [regulated,dite_eq_left (show 0 < ε from he),ScalarField.value_eq,packet_inner,packet_inner,
    zero_sub,sub_zero]
  rfl

theorem given_field (m : ℝ) (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ) :
    GivenField (C m κ lam ζ) (D m) κ lam 1 ζ := by
  refine ⟨hw, fun x => ?_, ?_⟩
  · by_cases hx : 0 < interval x
    · rw [C, ite_eq_left hx, (limit m κ lam ζ hx).limUnder_eq, mul_one]
    · simp [C, D, interval_neg, hx]
  · have h : 0 < interval ![0, 1, 0, 0] := by simp [interval]
    exact ⟨_, h, nonzero m h⟩

theorem locality_iff (m : ℝ) (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ)
    (hs : ζ = 1 ∨ ζ = -1) :
    Microcausal (C m κ lam ζ) ↔ ζ = -1 ∧ ‖κ‖ = ‖lam‖ := by
  have hf := given_field m κ lam hw ζ
  constructor
  · intro h
    simpa only [mul_one] using statistics_from_microcausality _ _ _ _ _ _ h hf
      (fun Λ hΛ _ _ => invariant m Λ hΛ) (Or.inl rfl) hs
  · rintro ⟨rfl, he⟩ x _
    rw [hf.form, he, even]
    simp

end
end Theory.MassiveScalar
