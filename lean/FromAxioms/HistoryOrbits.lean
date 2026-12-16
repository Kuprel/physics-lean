import FromAxioms.BoostedEnergy

/-!
# From A22 to the two time tests in the reconstruction of histories

A finite spectral sample has nonnegative weights. Its frequencies are
not assumed positive. One boost orbit in the physical spectrum is
required for each momentum with nonzero weight. Uniform tightness
allows arbitrarily large frequencies without a common first moment.
Only pointwise agreement in the limit with the finite experimental
correlations is needed.
-/
namespace FromAxioms.HistoryOrbits
open Filter Topology MeasureTheory LorentzSpectrum BoostedEnergy
noncomputable section

def wave (e t : ℝ) : ℂ := Complex.exp (((t*e : ℝ) : ℂ) * Complex.I)
theorem norm (e t : ℝ) : ‖wave e t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem variation (e t u : ℝ) : ‖wave e t - wave e u‖ ≤ dist t u * |e| := by
  have eq : wave e t - wave e u =
      (Complex.exp (Complex.I * (((t-u)*e : ℝ) : ℂ)) - 1) * wave e u := by
    unfold wave
    rw [sub_mul,one_mul,← Complex.exp_add]
    push_cast
    ring_nf
  rw [eq,norm_mul,norm,mul_one,dist_eq_norm,← Real.norm_eq_abs,← norm_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem integrated {e : ℝ} (he : 0 ≤ e) (r : ℝ) :
    0 ≤ (∫ t in (0:ℝ)..r, wave e t).im := by
  have cont : Continuous (wave e) := by unfold wave; fun_prop
  have eq : (∫ t in (0:ℝ)..r, wave e t).im = ∫ t in (0:ℝ)..r, Real.sin (t*e) := by
    change Complex.imCLM (∫ t in (0:ℝ)..r, wave e t) = _
    rw [← Complex.imCLM.intervalIntegral_comp_comm (cont.intervalIntegrable 0 r)]
    exact intervalIntegral.integral_congr fun t _ => Complex.exp_ofReal_mul_I_im (t*e)
  rw [eq]
  rcases he.eq_or_lt with h|h
  · simp [← h]
  rw [intervalIntegral.integral_comp_mul_right Real.sin h.ne',integral_sin,zero_mul,Real.cos_zero,
    smul_eq_mul]
  exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.cos_le_one _))

structure Sample where
  size : ℕ
  w : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ w i
  p : Fin size → Four

variable (D : Sample) (axis : Four → ℝ)
def trace (t : ℝ) := ∑ i, (D.w i : ℂ) * wave (axis (D.p i)) t
def total := ∑ i, D.w i
def tail (R : ℝ) := ∑ i, if R < |axis (D.p i)| then D.w i else 0

theorem bound {R : ℝ} (hr : 0 ≤ R) (t u : ℝ) :
    dist (trace D axis t) (trace D axis u) ≤
      total D * (dist t u * R) + tail D axis R * 2 := by
  rw [dist_eq_norm,trace,trace,total,tail,← Finset.sum_sub_distrib,
    Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (D.nonneg i)]
  split_ifs with h
  · have H := norm_sub_le (wave (axis (D.p i)) t) (wave (axis (D.p i)) u)
    rw [norm,norm,one_add_one_eq_two] at H
    exact (mul_le_mul_of_nonneg_left H (D.nonneg i)).trans (le_add_of_nonneg_left
      (mul_nonneg (D.nonneg i) (mul_nonneg dist_nonneg hr)))
  · rw [zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left ((variation _ _ _).trans
      (mul_le_mul_of_nonneg_left (le_of_not_gt h) dist_nonneg)) (D.nonneg i)

def tight (S : ℕ → Sample) :=
  (∃ M : ℝ, 0 < M ∧ ∀ k, total (S k) ≤ M) ∧
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ k, tail (S k) axis R ≤ ε

theorem resolution (S : ℕ → Sample) (h : tight axis S) :
    UniformEquicontinuous (fun k => trace (S k) axis) := by
  obtain ⟨⟨M,hm,mass⟩,tails⟩ := h
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hp
  obtain ⟨R,hr,small⟩ := tails (ε/4) (by positivity)
  refine ⟨ε/2/(M*R),by positivity,fun t u htu k => ?_⟩
  refine (bound _ _ hr.le t u).trans_lt ?_
  have h₁ := (lt_div_iff₀ (by positivity : 0 < M*R)).mp htu
  have h₂ := mul_le_mul_of_nonneg_right (mass k)
    (mul_nonneg (dist_nonneg (x := t) (y := u)) hr.le)
  linarith only [h₁,h₂,small k]

variable {Generator : Type*} (spectrum : Generator → Set ℝ)
  (a22 : SourceNode.A22 spectrum) (g : Generator) (ref : ℝ)

def realized := ∀ i, D.w i ≠ 0 → orbit (spectrum g) ref (D.p i)

include a22 in
theorem time_integral (future : ∀ p, forward p → 0 ≤ axis p)
    (h : realized D spectrum g ref) (r : ℝ) : 0 ≤ (∫ t in (0:ℝ)..r, trace D axis t).im := by
  have cont (i) : Continuous (fun t => (D.w i : ℂ) * wave (axis (D.p i)) t) := by
    unfold wave
    fun_prop
  unfold trace
  rw [intervalIntegral.integral_finsetSum (fun i _ => (cont i).intervalIntegrable _ _),
    Complex.im_sum]
  apply Finset.sum_nonneg
  intro i _
  rw [intervalIntegral.integral_const_mul,Complex.im_ofReal_mul]
  by_cases hi : D.w i = 0
  · simp [hi]
  exact mul_nonneg (D.nonneg _) (integrated (future _ (support spectrum a22 g ref (h i hi))) r)

open FiniteHistoryTests

def sampled (u : ℕ → ℝ → ℂ) : Prop :=
  ∃ S : ℕ → Sample, tight axis S ∧ (∀ k, realized (S k) spectrum g ref) ∧
    ∀ t, Tendsto (fun k => dist (trace (S k) axis t) (u k t)) atTop (𝓝 0)

theorem joint_trace (S : ℕ → Sample) {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (close : ∀ t, Tendsto (fun k => dist (trace (S k) axis t) (u k t)) atTop (𝓝 0))
    (limit : joint u f) : joint (fun k => trace (S k) axis) f := by
  intro K ε hp N
  have h : ∀ᶠ k in atTop, ∀ t ∈ K, dist (trace (S k) axis t) (u k t) < ε/2 :=
    (eventually_all_finset K).mpr fun t _ => (close t).eventually (gt_mem_nhds (half_pos hp))
  obtain ⟨m,hm⟩ := eventually_atTop.1 h
  obtain ⟨k,hk,ok⟩ := limit K (ε/2) (half_pos hp) (max m N)
  refine ⟨k,(le_max_right _ _).trans hk,fun t ht => ?_⟩
  have d := dist_triangle (trace (S k) axis t) (u k t) (f t)
  linarith [hm k ((le_max_left _ _).trans hk) t ht,ok t ht]

include a22 in
theorem time_test {u : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (future : ∀ p, forward p → 0 ≤ axis p)
    (model : sampled axis spectrum g ref u) (limit : joint u f) :
    UniformContinuous f ∧ IntervalEnergy.readings f := by
  obtain ⟨S,ht,hr,hc⟩ := model
  have fit := joint_trace axis S hc limit
  have hu := resolution axis S ht
  refine ⟨FiniteHistoryTests.continuous hu fit,transfer hu fit ?_⟩
  intro n ε hp
  exact Eventually.of_forall fun k =>
    (neg_nonpos.mpr hp.le).trans (time_integral (S k) axis spectrum a22 g ref future (hr k) _)

open QubitFromModel QuantumConsequences QuantumTheory LaboratoryLimit
  LaboratoryCluster LocalVacuum HistoryMotion HistorySpectrum HistoryEnergy

variable {A ι F : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [AddCommGroup F] [Module ℂ F] (B : Histories A ι F)
  {systems : ℕ → StateCount.System} {V G H : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [Group H] {ρ : G →* (V →L[ℝ] V)}
  {X : Set V} {M : Model ρ X systems H} {ops : Family systems}
  (rules : Rules M ops) (P : Samples ops A)

def measured (d : ℝ × ℝ) :=
  ∀ a, sampled axis spectrum g ref (FiniteHistoryTests.signal B rules P d a)

omit [StarModule ℂ A] in
include a22 in
theorem tests (s : State A) (hs : approximable rules P s) {d : ℝ × ℝ}
    (future : ∀ p, forward p → 0 ≤ axis p)
    (model : measured axis spectrum g ref B rules P d) : HistoryEnergy.tests B s d := by
  have h (a : A) := time_test axis spectrum a22 g ref future (model a)
    (joint_samples B rules P s hs d a)
  exact ⟨fun a => (Complex.continuous_re.comp (h a).1.continuous).continuousAt,fun a => (h a).2⟩

omit [StarModule ℂ A] in
include a22 in
theorem directions (s : State A) (hs : approximable rules P s)
    (left : measured (fun p => p.1.1) spectrum g ref B rules P (1,0))
    (right : measured (fun p => p.1.2) spectrum g ref B rules P (0,1)) :
    HistoryEnergy.experiments B s :=
  ⟨tests _ spectrum a22 g ref B rules P s hs (fun _ hp => hp.1) left,
    tests _ spectrum a22 g ref B rules P s hs (fun _ hp => hp.2.1) right⟩

end
end FromAxioms.HistoryOrbits
