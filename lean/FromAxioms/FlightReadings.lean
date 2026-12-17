import FromAxioms.GasCalibration

/-!
# A kinetic equation from shrinking flights and binary event counts

Short flights sample differences of populations. Event counters
resolve the two directions separately. A common measure includes
their shared rate and both final-state multiplicities. The passage
to the limit uses domination on the original, possibly continuous,
momentum space.
-/
namespace FromAxioms
noncomputable section
open MeasureTheory Filter Topology Real Set SourceNode BoltzmannCollision BoltzmannCurrent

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
open FlightReadings

variable {P : Type*} [MeasurableSpace P]

structure SourceNode.A19.flights (μ : Measure P) (ν : Measure (Channel P))
    (p : P → Four) (f : Four → P → ℝ) (x : Four) : Prop where
  positive : ∀ q, 0 < f x q
  elastic : ∀ᵐ a ∂ν, p a.1.1 + p a.1.2 = p a.2.1 + p a.2.2
  cells : ∀ i, Budget μ (fun q => p q i) (line f x i) 0
  logCounts : let φ := fun q => -log (f x q)
              Integrable (event (f x) φ) ν ∧ Integrable (fun a => event (f x) φ a.swap) ν
  compare : ∀ φ : P → ℝ, Integrable (fun q => φ q * streaming p f x q) μ →
    Integrable (transfer (f x) φ) ν →
    (∀ n, AEStronglyMeasurable (fun q => φ q * flight p f x n q) μ) ∧
    (∃ b : P → ℝ, Integrable b μ ∧ ∀ n, ∀ᵐ q ∂μ, ‖φ q * flight p f x n q‖ ≤ b q) ∧
    Tendsto (fun n => (∫ q, φ q * flight p f x n q ∂μ) -
      ∫ a, event (f x) φ a + event (f x) φ a.swap ∂ν) atTop (𝓝 0)

namespace FlightReadings
variable {μ : Measure P} {ν : Measure (Channel P)}
    {p : P → Four} {f : Four → P → ℝ} {x : Four}

theorem boltzmann_equation (h : A19.flights μ ν p f x) : equation μ ν p f x := by
  intro φ hφ ht
  obtain ⟨meas,⟨b,hb,bound⟩,counts⟩ := h.compare φ hφ ht
  have limit : Tendsto (fun n => ∫ q, φ q * flight p f x n q ∂μ) atTop
      (𝓝 (∫ q, φ q * streaming p f x q ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence b meas hb bound ?_
    have d (i : Fin 4) : ∀ᵐ q ∂μ, DifferentiableAt ℝ (fun t => line f x i t q) 0 := by
      obtain ⟨s,hs,_,_,k⟩ := (h.cells i).envelope
      exact k.mono fun _ hk => (hk 0 (mem_of_mem_nhds hs)).2.1
    filter_upwards [ae_all_iff.mpr d] with q hq
    exact (stream hq).const_mul _
  simp only [net] at counts
  exact sub_eq_zero.mp (tendsto_nhds_unique
    (limit.sub_const (collision ν (f x) φ)) counts)

theorem finite (h : A19.flights μ ν p f x) : Integrable (production (f x)) ν := by
  obtain ⟨a,b⟩ := h.logCounts
  rw [← log_test h.positive]
  exact (a.add b).congr (ae_of_all _ fun u => net _ _ u)

theorem entropy_production (h : A19.flights μ ν p f x) :
    0 ≤ divergence (current μ p f) x ∧
    (divergence (current μ p f) x = 0 ↔ ∀ᵐ a ∂ν, pair (f x) a.1 = pair (f x) a.2) :=
  h_theorem h.positive (fun i => regular (h.cells i)) (finite h) (boltzmann_equation h)

theorem momentum_balance (h : A19.flights μ ν p f x) (i : Fin 4)
    (a : Integrable (fun q => p q i * streaming p f x q) μ)
    (b : Integrable (transfer (f x) (fun q => p q i)) ν) :
    (∫ q, p q i * streaming p f x q ∂μ) = 0 :=
  (boltzmann_equation h _ a b).trans (momentum h.elastic _ i)

end FlightReadings
end
end FromAxioms
