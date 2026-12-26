import math.GasCalibration

/-!
# A kinetic equation from shrinking flights and binary event counts

Short flights sample differences of populations. Event counters
resolve the two directions separately. A common measure includes
their shared rate and both final-state multiplicities. The passage
to the limit uses domination on the original, possibly continuous,
momentum space.
-/
namespace Theory
noncomputable section
open MeasureTheory Filter Topology Real Set BoltzmannCollision BoltzmannCurrent

namespace FlightReadings
variable {P : Type*} [MeasurableSpace P]

/-- A local population and slope budget. This is a bound on cells
and their readout gains, before taking the entropy moment. -/
structure Budget (μ : Measure P) (w : P → ℝ) (F : ℝ → P → ℝ) (t : ℝ) : Prop where
  values : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun q => w q * entropy (F r q)) μ
  slopes : AEStronglyMeasurable (integrand w F t) μ
  envelope : ∃ s ∈ 𝓝 t, ∃ b : P → ℝ, Integrable b μ ∧ ∀ᵐ q ∂μ, ∀ r ∈ s,
    0 < F r q ∧ DifferentiableAt ℝ (fun x => F x q) r ∧
    |w q| * (1 + |log (F r q)|) * (F r q + |deriv (fun x => F x q) r|) ≤ b q

/-- A statement about the individual cells on a common interval about t. -/
def nearby (μ : Measure P) (t : ℝ) (Q : P → ℝ → Prop) : Prop :=
  ∃ s ∈ 𝓝 t, ∀ᵐ q ∂μ, ∀ r ∈ s, Q q r

theorem Budget.of_local {μ : Measure P} {w : P → ℝ} {F : ℝ → P → ℝ} {t : ℝ}
    (read : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (fun q => w q * entropy (F r q)) μ)
    (pos : nearby μ t (fun q r => 0 < F r q))
    (smooth : nearby μ t (fun q r => DifferentiableAt ℝ (fun x => F x q) r))
    (size : ∃ b : P → ℝ, Integrable b μ ∧ nearby μ t (fun q r =>
      |w q| * (1 + |log (F r q)|) * (F r q + |deriv (fun x => F x q) r|) ≤ b q)) :
    Budget μ w F t := by
  classical
  obtain ⟨u,hu,pu⟩ := pos
  obtain ⟨v,hv,dv⟩ := smooth
  obtain ⟨b,hb,k,hk,bk⟩ := size
  refine ⟨read,?_,u ∩ v ∩ k,inter_mem (inter_mem hu hv) hk,b,hb,?_⟩
  · let f (r : ℝ) (q : P) := w q * entropy (F r q)
    let slope (z : ℝ) (q : P) :=
      if AEStronglyMeasurable (f (t+z)) μ then z⁻¹ • (f (t+z) q - f t q) else 0
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] 0) (f := slope) (fun z => ?_) ?_
    · by_cases e : AEStronglyMeasurable (f (t+z)) μ
      · simp only [slope,ite_eq_left e]
        exact (e.sub read.self_of_nhds).const_smul (z⁻¹ : ℝ)
      · simp only [slope,ite_eq_right e]
        exact aestronglyMeasurable_const
    · filter_upwards [pu,dv] with q hp hd
      have de : HasDerivAt (fun r => f r q) (integrand w F t q) t :=
        (chain (hd t (mem_of_mem_nhds hv)).hasDerivAt (hp t (mem_of_mem_nhds hu))).const_mul (w q)
      apply de.tendsto_slope_zero.congr'
      have lim : Tendsto (fun z => t+z) (𝓝[≠] (0:ℝ)) (𝓝 t) := by
        simpa using (tendsto_const_nhds (x := t)).add
          (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝 0))
      filter_upwards [lim.eventually read] with z hz
      exact (ite_eq_left (show AEStronglyMeasurable (f (t+z)) μ from hz)).symm
  · filter_upwards [pu,dv,bk] with q hp hd hq r hr
    exact ⟨hp r hr.1.1,hd r hr.1.2,hq r hr.2⟩

/-- The cell budget already bounds the absolute particle count. -/
theorem Budget.count {μ : Measure P} {w : P → ℝ} {F : ℝ → P → ℝ} {t : ℝ}
    (h : Budget μ w F t) (meas : AEStronglyMeasurable (fun q => w q * F t q) μ) :
    Integrable (fun q => w q * F t q) μ := by
  obtain ⟨u,hu,b,hb,bound⟩ := h.envelope
  apply hb.mono' meas
  filter_upwards [bound] with q hq
  obtain ⟨pos,_,lim⟩ := hq t (mem_of_mem_nhds hu)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos pos]
  exact le_trans (mul_le_mul
    (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (abs_nonneg _)))
    (le_add_of_nonneg_right (abs_nonneg _)) pos.le (by positivity)) lim

/-- Elastic collisions contribute exactly zero to the momentum transfer. -/
theorem integrable_momentum {ν : Measure (Channel P)} {p : P → Four}
    (h : elastic p ν) (f : P → ℝ) (i : Fin 4) : Integrable (transfer f (fun q => p q i)) ν := by
  apply (integrable_zero _ _ ν).congr
  filter_upwards [h] with a ha
  have he := congrFun ha i
  simp only [Pi.add_apply] at he
  simp [transfer,he]

theorem regular {μ : Measure P} {w : P → ℝ} {F : ℝ → P → ℝ} {t : ℝ}
    (h : Budget μ w F t) : Regular μ w F t := by
  obtain ⟨s,hs,b,hb,bound⟩ := h.envelope
  refine ⟨h.values,hb.mono' h.values.self_of_nhds ?_,h.slopes,s,hs,b,hb,?_⟩
  · filter_upwards [bound] with q hq
    obtain ⟨pos,_,lim⟩ := hq t (mem_of_mem_nhds hs)
    rw [Real.norm_eq_abs,abs_mul,entropy,abs_mul,abs_of_pos pos]
    apply le_trans _ lim
    rw [mul_comm (F t q) |1 - log (F t q)|,← mul_assoc]
    apply mul_le_mul _ (le_add_of_nonneg_right (abs_nonneg _)) pos.le (by positivity)
    exact mul_le_mul_of_nonneg_left
      (by simpa using abs_sub (1:ℝ) (log (F t q))) (abs_nonneg _)
  · filter_upwards [bound] with q hq r hr
    obtain ⟨pos,d,lim⟩ := hq r hr
    refine ⟨pos,d,le_trans ?_ lim⟩
    rw [integrand,abs_mul,abs_mul,abs_neg,← mul_assoc]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (abs_nonneg _))
      (le_add_of_nonneg_left pos.le) (abs_nonneg _) (by positivity)

def step (n : ℕ) := 1 / ((n:ℝ)+1)

def flight (p : P → Four) (f : Four → P → ℝ) (x : Four) (n : ℕ) (q : P) :=
  ∑ i, p q i * ((step n)⁻¹ * (line f x i (step n) q - line f x i 0 q))

theorem stream {p : P → Four} {f : Four → P → ℝ} {x : Four} {q : P}
    (d : ∀ i, DifferentiableAt ℝ (fun t => line f x i t q) 0) :
    Tendsto (fun n => flight p f x n q) atTop (𝓝 (streaming p f x q)) := by
  have small : Tendsto step atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => show 0 < step n by unfold step; positivity⟩
  unfold flight streaming
  apply tendsto_finsetSum
  intro i _
  simpa only [Function.comp_def,zero_add,smul_eq_mul] using
    (((d i).hasDerivAt.tendsto_slope_zero_right.comp small).const_mul (p q i))

def event (f φ : P → ℝ) (a : Channel P) :=
  f a.1.1 * f a.1.2 * ((φ a.2.1 + φ a.2.2) - (φ a.1.1 + φ a.1.2))

theorem net (f φ : P → ℝ) (a : Channel P) :
    event f φ a + event f φ a.swap = transfer f φ a := by
  simp only [event,Prod.fst_swap,Prod.snd_swap,transfer,pair]
  ring
end FlightReadings
end
end Theory
