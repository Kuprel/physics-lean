import FromAxioms.MassiveModes

/-!
# The charged massive scalar at spacelike separation

Work in an equal-time frame with the separation along the third axis.
The same L² space and charged field operators as in `ScalarField` suffice.
We cut the individual positive-energy profiles down to the massive shell
before computing their two vacuum orderings. The pointwise functions used
for the locality test are extended by zero outside the spacelike region.
No timelike boundary value or value on the cone is asserted here.
-/

namespace FromAxioms.MassiveScalar
noncomputable section
open MeasureTheory Set Filter Topology SpectralBoost SpinStatistics PremiseLinks MassiveModes
open scoped InnerProductSpace ComplexConjugate

variable {ε : ℝ}

theorem square_integrable (m : ℝ) (he : 0 < ε) (r : ℝ) :
    MemLp ((region m).indicator (ScalarField.profile ε 0 r)) 2 VacuumModes.quadrant :=
  (ScalarField.square_integrable he 0 r).indicator (isOpen_region m).measurableSet

def packet (m : ℝ) (he : 0 < ε) (r : ℝ) : ScalarField.H :=
  (square_integrable m he r).toLp _

theorem packet_inner (m : ℝ) (he : 0 < ε) (l r : ℝ) :
    ⟪packet m he l, packet m he r⟫_ℂ = LocalSpin.W (spectrum m) ε (l-r) := by
  rw [L2.inner_def, LocalSpin.W]
  change _ = ∫ p in region m, _ ∂(volume : Measure Mom)
  rw [← restrict_quadrant, ← integral_indicator (isOpen_region m).measurableSet]
  apply integral_congr_ae
  filter_upwards [(square_integrable m he l).coeFn_toLp, (square_integrable m he r).coeFn_toLp]
    with p h₁ h₂
  rw [packet,packet,h₁,h₂,RCLike.inner_apply']
  by_cases hp : p ∈ region m
  · simp only [indicator_of_mem hp, ScalarField.overlap, VacuumModes.wave, ← Complex.exp_add]
    congr 1
    unfold energy
    push_cast
    linear_combination ((ε:ℂ)*p.1 + ε*p.2) * Complex.I_sq
  · simp [indicator_of_notMem hp]

theorem charges (m q : ℝ) (κ lam : ℂ) (he : 0 < ε) (r : ℝ) (p : ScalarField.State) :
    let f := packet m he r
    ScalarField.Q q (ScalarField.phi κ lam f p) - ScalarField.phi κ lam f (ScalarField.Q q p)
      = (-(q : ℂ)) • ScalarField.phi κ lam f p ∧
    ScalarField.Q q (ScalarField.phiStar κ lam f p) - ScalarField.phiStar κ lam f (ScalarField.Q q p)
      = (q : ℂ) • ScalarField.phiStar κ lam f p :=
  ScalarField.charges q κ lam _ p

abbrev Event := SpinFrame.Four
def normFactor : ℂ := 4 * (Real.pi : ℂ)^2

def radial (m r : ℝ) : ℂ := (mass (spectrum m) r : ℂ) / normFactor

theorem boundary (m : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Tendsto (fun ε => LocalSpin.W (spectrum m) ε r / normFactor)
      (𝓝[>] 0) (𝓝 (radial m |r|)) := by
  simpa [radial] using (LocalSpin.boundary (spectrum m) hr).div_const normFactor

def D (m : ℝ) (x : Event) :=
  if 0 < interval x then radial m (Real.sqrt (interval x)) else 0

theorem nonzero (m : ℝ) {x : Event} (hx : 0 < interval x) : D m x ≠ 0 := by
  rw [D, if_pos hx, radial]
  apply div_ne_zero (Complex.ofReal_ne_zero.mpr (positive m (Real.sqrt_pos.mpr hx)).ne')
  unfold normFactor
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

theorem invariant (m : ℝ) (Λ : SpinFrame.Frame) (hΛ : IsFrameChange Λ) (x : Event) :
    D m (Λ.mulVec x) = D m x := by simp only [D, frame_change_keeps_interval Λ hΛ]

theorem even (m : ℝ) (x : Event) : D m (-x) = D m x := by simp only [D,interval_neg]

def regulated (m : ℝ) (κ lam : ℂ) (ζ : ℝ) (x : Event) (ε : ℝ) :=
  if he : 0 < ε then
    ScalarField.value κ lam ζ (packet m he 0) (packet m he (Real.sqrt (interval x)))
  else 0

theorem limit (m : ℝ) (κ lam : ℂ) (ζ : ℝ) {x : Event} (hx : 0 < interval x) :
    Tendsto (regulated m κ lam ζ x) (𝓝[>] 0)
      (𝓝 (((‖κ‖ ^ 2 : ℝ) : ℂ) * D m x + ((ζ * ‖lam‖ ^ 2 : ℝ) : ℂ) * D m (-x))) := by
  have hr := Real.sqrt_pos.mpr hx
  have h₁ := boundary m (neg_ne_zero.mpr hr.ne')
  have h₂ := boundary m hr.ne'
  rw [abs_neg,abs_of_pos hr] at h₁
  rw [abs_of_pos hr] at h₂
  rw [even, D, if_pos hx]
  refine ((h₁.const_mul _).add (h₂.const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  rw [regulated,dif_pos (show 0 < ε from he),ScalarField.value_eq,packet_inner,packet_inner,
    zero_sub,sub_zero]
  rfl

def C (m : ℝ) (κ lam : ℂ) (ζ : ℝ) (x : Event) :=
  if 0 < interval x then limUnder (𝓝[>] (0:ℝ)) (regulated m κ lam ζ x) else 0

theorem given_field (m : ℝ) (κ lam : ℂ) (hw : κ ≠ 0 ∨ lam ≠ 0) (ζ : ℝ) :
    GivenField (C m κ lam ζ) (D m) κ lam 1 ζ := by
  refine ⟨hw, fun x => ?_, ?_⟩
  · by_cases hx : 0 < interval x
    · rw [C, if_pos hx, (limit m κ lam ζ hx).limUnder_eq, mul_one]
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
end FromAxioms.MassiveScalar
