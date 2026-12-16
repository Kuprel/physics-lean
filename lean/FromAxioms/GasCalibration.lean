import FromAxioms.PairFreezeOut
import FromAxioms.GasLightSheet
import FromAxioms.PhysicalSources

/-!
# Abundance, equilibrium and finite gas beams

The sign of the expanding abundance follows from its evolution.
Elastic collisions admit a positive stationary distribution. For
finitely many modes this realization also has finite, controlled
moments along a beam.
-/
namespace FromAxioms.GasCalibration
noncomputable section
open Set Filter Topology Real MeasureTheory

section Abundance
open PairFreezeOut

/-- A negative abundance would have a last zero before the negative
value, but every zero has strictly positive right derivative. -/
theorem nonnegative {Y : ℝ → ℝ} {k b s : ℝ} (hs : 0 < s) (hk : 0 < k)
    (hb : 0 < b) (init : 0 ≤ Y s)
    (ode : ∀ t ≥ s, HasDerivAt Y (rhs k b t (Y t)) t) :
    ∀ x ≥ s, 0 ≤ Y x := by
  intro x hx
  by_contra! neg
  have cont : ContinuousOn Y (Icc s x) :=
    fun t ht => (ode t ht.1).continuousAt.continuousWithinAt
  let Z := Icc s x ∩ Y ⁻¹' {0}
  have compact : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨a,ha,ea⟩ := intermediate_value_Icc' hx cont (show 0 ∈ Icc (Y x) (Y s) from ⟨neg.le,init⟩)
  obtain ⟨t,ht,maximal⟩ := compact.exists_isGreatest ⟨a,ha,ea⟩
  have et : Y t = 0 := ht.2
  have pt := hs.trans_le ht.1.1
  have lt : t < x := ht.1.2.lt_of_ne fun he => neg.ne (he ▸ et)
  have pos : 0 < rhs k b t (Y t) := by
    rw [rhs,et,zero_pow (by decide : 2 ≠ 0),sub_zero,equilibrium]
    positivity
  have step := (ode t ht.1.1).tendsto_slope_zero_right.eventually (lt_mem_nhds pos)
  have small : ∀ᶠ h in 𝓝[>] (0:ℝ), h < x-t :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.mpr lt))
  obtain ⟨h,slope,limit,hh⟩ := (step.and (small.and self_mem_nhdsWithin)).exists
  have hp : 0 < h := hh
  have inc : 0 < Y (t+h) := by
    change 0 < h⁻¹ • (Y (t+h) - Y t) at slope
    rw [smul_eq_mul,et,sub_zero] at slope
    exact pos_of_mul_pos_right slope (by positivity)
  have mid : t+h ≤ x := by linarith
  have sub : Icc (t+h) x ⊆ Icc s x := Icc_subset_Icc (ht.1.1.trans (by linarith)) le_rfl
  obtain ⟨r,hr,er⟩ := intermediate_value_Icc' mid (cont.mono sub)
    (show 0 ∈ Icc (Y x) (Y (t+h)) from ⟨neg.le,inc.le⟩)
  exact (show t < r from (lt_add_of_pos_right _ hp).trans_le hr.1).not_ge
    (maximal (show r ∈ Z from ⟨sub hr,er⟩))

theorem abundance {s b r h : ℝ} {H Y : ℝ → ℝ}
    (hs : 0 < s) (hb : 0 < b) (hr : 0 < r) (hh : 0 < h)
    (start : Y s = equilibrium b s)
    (expansion : ∀ x ≥ s, 0 ≤ H x ∧ (H x)^2 = h^2 / x^4)
    (balance : ∀ x ≥ s, HasDerivAt Y
      (x^3 * source r b x (Y x / x^3) / (x * H x)) x) :
    ∀ x ≥ s, 0 ≤ Y x :=
  nonnegative (k := 2*r/h) hs (by positivity) hb
    (by rw [start,equilibrium]; positivity) (fun t ht =>
      freeze_out (hs.trans_le ht) hh (expansion t ht).1 (expansion t ht).2 hr.le (balance t ht))

end Abundance

section Equilibrium
open BoltzmannCollision BoltzmannCurrent
variable {P : Type*} [MeasurableSpace P] (μ : Measure P) (ν : Measure (Channel P))
  (p : P → Four) (β : ℝ)

def gibbs (q : P) := exp (-β * p q 0)

/-- Reversibility and conservation make the collision integrand zero
on every allowed channel, including for unbounded test functions. -/
theorem balance (elasticity : elastic p ν) (φ : P → ℝ) :
    transfer (gibbs p β) φ =ᵐ[ν] 0 := by
  filter_upwards [elasticity] with a ha
  have h := congrFun ha 0
  simp only [Pi.add_apply] at h
  simp only [transfer,pair,gibbs,← exp_add,← mul_add,h,sub_self,zero_mul,Pi.zero_apply]

theorem boltzmann (elasticity : elastic p ν) (x : Four) :
    (∀ q, 0 < gibbs p β q) ∧
    equation μ ν p (fun _ => gibbs p β) x ∧
    (∀ φ, Integrable (transfer (gibbs p β) φ) ν) ∧
    (∀ i, HasDerivAt (fun t : ℝ => current μ p (fun _ => gibbs p β) (x + t • Pi.single i 1) i)
      0 0) := by
  refine ⟨fun _ => exp_pos _,?_,?_,fun i => hasDerivAt_const _ _⟩
  · intro φ _ _
    rw [collision,integral_eq_zero_of_ae (balance ν p β elasticity φ)]
    simp [streaming,line]
  · intro φ
    exact (integrable_zero _ _ _).congr (balance ν p β elasticity φ).symm

open GasFlux GasLightSheet LightSheets Raychaudhuri

/-- For a finite stationary gas all the differentiation and finite
moment conditions follow. The last inequality compares the measured
density with the initial geometric contraction. -/
theorem controls [Finite P] [MeasurableSingletonClass P] [IsFiniteMeasure μ]
    {I : Type*} (s : I → Set ℝ) (a22 : SourceNode.A22 s) (i : I)
    (spec : levels p ⊆ s i) {m : ℝ} (hs : shell p m)
    (J V : ℝ → Screen) (G ℏ c b : ℝ) (hh : 0 < ℏ)
    (cap : ∀ q, β * p q 0 ≤ b)
    (cut : (1+b) * (∫ q, weight p q * gibbs p β q ∂μ) ≤ -expansion J V 0 / (4 * (G * ℏ))) :
    Controls μ p (fun _ => gibbs p β) J V G ℏ c := by
  obtain ⟨L,lower⟩ := a22 i
  have floor : PremiseLinks.EnergyFloor (levels p) L := fun _ hx => lower (spec hx)
  refine ⟨?_,fun _ _ _ _ => Integrable.of_finite,?_,Integrable.of_finite,⟨b,?_,cut⟩⟩
  · intro t _
    refine ⟨Eventually.of_forall fun _ => Integrable.of_finite.aestronglyMeasurable,
      Integrable.of_finite,Integrable.of_finite.aestronglyMeasurable,
      univ,univ_mem,fun _ => 0,Integrable.of_finite,?_⟩
    filter_upwards with q r _
    exact ⟨exp_pos _,differentiableAt_const _,by simp [integrand]⟩
  · intro t _
    filter_upwards with q
    have hw := incoming floor hs q
    simp only [deriv_const',abs_zero,mul_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hw) (exp_pos _).le
  · filter_upwards with q
    exact ⟨exp_pos _,by simpa [gibbs] using cap q⟩

end Equilibrium
end
end FromAxioms.GasCalibration
