import math.VertexPauli
import math.VertexParameters
import math.MagneticResponse

/-!
# The one-loop anomalous magnetic moment

Use the Feynman-gauge one-vertex rule and its Wick continuation.
Only the Pauli part is needed. Its Euclidean integral is convergent,
and the photon mass and momentum transfer can vanish jointly.
-/
namespace Theory.FormFactor.Loop
noncomputable section
open Real MeasureTheory Filter Set Topology

def alpha (e : ℝ) := e^2/(4*π)

abbrev side := volume.restrict (Ioc (0:ℝ) 1)
abbrev squareMeasure := side.prod side

theorem inside : ∀ᵐ z ∂squareMeasure, z.1 ∈ Ioc (0:ℝ) 1 ∧ z.2 ∈ Ioc (0:ℝ) 1 := by
  unfold squareMeasure side
  rw [Measure.prod_restrict]
  exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)

variable {m : ℝ}

theorem lower (m s l : ℝ) {u t : ℝ} (hu : u ∈ Ioc (0:ℝ) 1) (ht : t ∈ Ioc (0:ℝ) 1) :
    m^2*u^2 ≤ delta m |s| l u t := by
  have := ht.1
  refine le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu.2))
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sub_nonneg.mpr ht.2))

theorem pos (hm : 0 < m) (s l : ℝ) {u t : ℝ} (hu : u ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Ioc (0:ℝ) 1) : 0 < delta m |s| l u t :=
  lt_of_lt_of_le (mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hu.1)) (lower m s l hu ht)

def weight (m : ℝ) (q z : ℝ × ℝ) :=
  m^2*z.2^2*(1-z.2) / delta m |q.1| q.2 z.2 z.1

theorem bound (hm : 0 < m) (q : ℝ × ℝ) :
    ∀ᵐ z ∂squareMeasure, ‖weight m q z‖ ≤ 1 := by
  filter_upwards [inside] with z hz
  have h := pos hm q.1 q.2 hz.2 hz.1
  have h' := sub_nonneg.mpr hz.2.2
  unfold weight
  rw [Real.norm_of_nonneg (by positivity),div_le_iff₀ h,one_mul]
  exact (mul_le_of_le_one_right (by positivity) (sub_le_self _ hz.2.1.le)).trans
    (lower m q.1 q.2 hz.2 hz.1)

theorem meas (m : ℝ) (q : ℝ × ℝ) : AEStronglyMeasurable (weight m q) squareMeasure :=
  (show Measurable (weight m q) by unfold weight delta; fun_prop).aestronglyMeasurable

theorem finite (hm : 0 < m) (q : ℝ × ℝ) : Integrable (weight m q) squareMeasure :=
  (integrable_const (1:ℝ)).mono' (meas m q) (bound hm q)

/-- The two external variables are spacelike Q² and a photon mass.
Absolute value extends the spacelike answer continuously across zero. -/
def F₂ (e m : ℝ) (q : ℝ × ℝ) : ℝ :=
  ∫ z, -e^2/(2*π)^4 * (2*z.2) * spinCoeff m z.2 *
    (∫ r : WickSpace, 1/(‖r‖^2 + delta m |q.1| q.2 z.2 z.1)^3) ∂squareMeasure

theorem pauli_integral (e : ℝ) (hm : 0 < m) (q : ℝ × ℝ) :
    F₂ e m q = alpha e / π * ∫ z, weight m q z ∂squareMeasure := by
  rw [F₂, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [inside] with z hz
  rw [wick (pos hm q.1 q.2 hz.2 hz.1)]
  have hd := pos hm q.1 q.2 hz.2 hz.1
  unfold spinCoeff weight alpha
  field_simp
  ring

theorem joint (e : ℝ) (hm : 0 < m) : Continuous (F₂ e m) := by
  simp_rw [funext (pauli_integral e hm)]
  refine continuous_const.mul (continuous_of_dominated (meas m) (bound hm)
    (integrable_const (1:ℝ)) ?_)
  filter_upwards [inside] with z hz
  exact Continuous.div₀ (by fun_prop) (by unfold delta; fun_prop)
    (fun q => (pos hm q.1 q.2 hz.2 hz.1).ne')

theorem at_zero (e : ℝ) (hm : 0 < m) : F₂ e m (0,0) = alpha e/(2*π) := by
  have h : (∫ z, weight m (0,0) z ∂squareMeasure) =
      ∫ _t in (0:ℝ)..1, ∫ u in (0:ℝ)..1, 1-u := by
    have h0 : weight m (0,0) =ᵐ[squareMeasure] fun z => 1-z.2 := by
      filter_upwards [inside] with z hz
      have hu := hz.2.1
      simp only [weight,delta,abs_zero,zero_mul,add_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,
        not_false_eq_true]
      field_simp
    rw [integral_congr_ae h0,integral_prod _ ((finite hm _).congr h0)]
    simp only [side,intervalIntegral.integral_of_le zero_le_one]
  rw [pauli_integral e hm,h,intervalIntegral.integral_const,
    intervalIntegral.integral_sub (g := fun u => u) intervalIntegrable_const
      (continuous_id.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem remove_regulator (e : ℝ) (hm : 0 < m) :
    Tendsto (F₂ e m) (𝓝 (0,0)) (𝓝 (alpha e/(2*π))) :=
  (at_zero e hm) ▸ (joint e hm).tendsto (0,0)

/-- Normalize out the tree charge. The Dirac form factor cancels in
the difference between the magnetic and charge responses. -/
theorem schwinger (e : ℝ) (hm : 0 < m) {F₁ : ℝ → ℂ} (h₁ : ContinuousAt F₁ 0) :
    let P : ℝ → ℂ := fun s => F₂ e m (s,0)
    Tendsto (fun t => 2*(m:ℂ)*moment F₁ P m t - charge F₁ P m t)
      (𝓝[≠] 0) (𝓝 ((alpha e/(2*π):ℝ) : ℂ)) := by
  intro P
  have hp : Continuous P := Complex.continuous_ofReal.comp
    ((joint e hm).comp (continuous_id.prodMk continuous_const))
  rw [← at_zero e hm]
  exact anomaly hm h₁ hp.continuousAt

/-- With F₁(0) = 1 the spin-½ definition μ = g/(4m) yields the same limit. -/
theorem g_minus_two (e : ℝ) (hm : 0 < m) {F₁ : ℝ → ℂ} (h₁ : ContinuousAt F₁ 0)
    (hc : F₁ 0 = 1) :
    let P : ℝ → ℂ := fun s => F₂ e m (s,0)
    Tendsto (fun t => (4*(m:ℂ)*moment F₁ P m t - 2)/2)
      (𝓝[≠] 0) (𝓝 ((alpha e/(2*π):ℝ) : ℂ)) := by
  intro P
  have hp : Continuous P := Complex.continuous_ofReal.comp
    ((joint e hm).comp (continuous_id.prodMk continuous_const))
  have h := static_charge hm h₁ hp.continuousAt
  rw [hc] at h
  have t := ((schwinger e hm h₁).add (h.mono_left nhdsWithin_le_nhds)).sub_const 1
  rw [add_sub_cancel_right] at t
  exact t.congr fun _ => by dsimp [P]; ring

end
end Theory.FormFactor.Loop
