import FromAxioms.OrderKernel

/-!
# Restricting a word to either of the two time orders

Velocity is constant across the chosen pair, so the indicator is
constant along the complex direction used to obtain the boundary.
Uniform estimates allow the central depth to vanish with the others.
-/
namespace FromAxioms.OrderCut
open Filter Topology Function MeasureTheory Set
open SectionDecay (Times Profiles Tests q)
open TimeKernel (J)
open ScalarTransfer (Model)
open SmearFourth (Weak)
noncomputable section
variable (c : OrderCut) {t y : ℝ} {ht : Weak t} (A : Model ht)

def window (b : Bool) : Set (Times c.size) :=
  if b then c.region else TimeOrder.before c.j c.i

theorem window_meas (b : Bool) : MeasurableSet (c.window b) := by
  cases b <;> exact TimeOrder.measurable _ _

theorem window_shift (b : Bool) (t : Times c.size) (x : ℝ) :
    t + x • c.velocity ∈ c.window b ↔ t ∈ c.window b := by
  cases b
  · change t c.j + x*c.velocity c.j < t c.i + x*c.velocity c.i ↔ t c.j < t c.i
    rw [c.adjacent,add_lt_add_iff_right]
  exact c.stable t x

theorem window_flip (t : Times c.size) :
    t ∘ c.flip ∈ c.window false ↔ t ∈ c.window true := by
  change t (c.flip c.j) < t (c.flip c.i) ↔ t c.i < t c.j
  rw [c.flip_i,c.flip_j]

def restricted (b : Bool) (δ : ℝ) : TimeKernel.Kernel c.size ℂ :=
  (c.window b).indicator (c.kernel A δ)

theorem restricted_read (b : Bool) (δ : ℝ) (r : Times c.size) (y : ℝ) (g : Profiles c.size) :
    c.restricted A b δ r y g =
      (c.window b).indicator (fun u => c.kernel A δ u y g) r := by
  by_cases e : r ∈ c.window b
  · simp [restricted,e]
  simp [restricted,e]

theorem inside (b : Bool) (δ : ℝ) (r : Times c.size) (e : r ∈ c.window b) :
    c.restricted A b δ r = c.kernel A δ r := indicator_of_mem e _

theorem outside (b : Bool) (δ : ℝ) (r : Times c.size) (e : r ∉ c.window b) :
    c.restricted A b δ r = 0 := indicator_of_notMem e _

theorem uniform (b : Bool) :
    ∃ d B, 0 ≤ B ∧ ∀ δ, TimeKernel.Bound (c.restricted A b δ) d B := by
  obtain ⟨d,B,h,e⟩ := c.growth A
  refine ⟨d,B,h,fun δ r g y p u => ?_⟩
  by_cases k : r ∈ c.window b
  · rw [c.inside A b δ r k]
    exact e δ r g y p u
  rw [c.outside A b δ r k]
  change ‖(0:ℂ)‖ * _ ≤ _
  rw [norm_zero,zero_mul]
  positivity

theorem family (b : Bool) (δ : ℝ) : TimeKernel.Family (c.restricted A b δ) c.velocity := by
  obtain ⟨d,B,h,e⟩ := c.uniform A b
  refine ⟨fun s u F y p a => ?_,fun r g z hz => ?_,d,B,h,e δ⟩
  · have j : Continuous (fun t : Times c.size => q (t-u) F) :=
      SectionDecay.joint.comp ((continuous_id.sub continuous_const).prodMk continuous_const)
    have l : Continuous (fun t => c.kernel A δ (t+s) y (q (t-u) F)) :=
      c.values A p a continuous_const (continuous_id.add continuous_const) j
    have k : MeasurableSet {t | t+s ∈ c.window b} :=
      (c.window_meas b).preimage (measurable_id.add measurable_const)
    have m : (fun t => c.restricted A b δ (t+s) y (q (t-u) F)) =
        {t | t+s ∈ c.window b}.indicator (fun t => c.kernel A δ (t+s) y (q (t-u) F)) := by
      funext t
      rw [restricted_read]
      by_cases v : t+s ∈ c.window b <;> simp [v]
    rw [m]
    exact l.aestronglyMeasurable.indicator k
  by_cases q : r ∈ c.window b
  · simp_rw [fun w : ℂ => c.inside A b δ (r+w.re • c.velocity)
      ((c.window_shift b r w.re).mpr q)]
    exact c.hol A r g δ hz
  simp_rw [fun w : ℂ => c.outside A b δ (r+w.re • c.velocity)
    (mt (c.window_shift b r w.re).mp q)]
  exact differentiableAt_const _

theorem integral (b : Bool) (δ : ℝ) (F : Tests c.size) (y : ℝ) :
    J (c.restricted A b δ) F y =
      ∫ r in c.window b, c.kernel A δ r y (q r F) := by
  rw [← integral_indicator (c.window_meas b),J]
  congr 1
  funext r
  rw [restricted_read]
  by_cases h : r ∈ c.window b <;> simp [h]

theorem continuous_J (b : Bool) (p : 0 < y) (u : y ≤ 1) :
    Continuous (fun x : ℝ × Tests c.size => J (c.restricted A b x.1) x.2 y) := by
  obtain ⟨d,B,h,e⟩ := c.uniform A b
  have v := u.trans one_le_two
  have m (r : Times c.size) : Continuous (fun x : ℝ × Tests c.size =>
      c.restricted A b x.1 r y (q r x.2)) := by
    by_cases a : r ∈ c.window b
    · simp_rw [fun x : ℝ => c.inside A b x r a]
      exact c.values A p v continuous_fst continuous_const
        (SectionDecay.joint.comp (continuous_const.prodMk continuous_snd))
    simp_rw [fun x : ℝ => c.outside A b x r a]
    exact continuous_const
  apply continuous_iff_continuousAt.mpr
  intro x
  unfold J
  let w := (TimeKernel.A d B 0 x.2+1)/y^d
  refine continuousAt_of_dominated (x₀ := x) (μ := volume (α := Times c.size))
    (F := fun (z : ℝ × Tests c.size) (r : Times c.size) => c.restricted A b z.1 r y (q r z.2))
    (bound := fun r => SectionDecay.tail r * w) ?_ ?_ (SectionDecay.integrable.mul_const w)
    (Eventually.of_forall fun r => (m r).continuousAt)
  · exact Eventually.of_forall fun z => TimeKernel.measurable (c.family A b z.1) z.2 p v
  unfold w
  filter_upwards [(((TimeKernel.continuous_A d B 0).comp continuous_snd).tendsto x).eventually_lt_const
    (lt_add_one (TimeKernel.A d B 0 x.2))] with z hz
  refine Eventually.of_forall fun r => ?_
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact (TimeKernel.centered (e z.1) h r z.2 p v).trans
    (mul_le_mul_of_nonneg_left hz.le (SectionDecay.tail_nonneg _))

def form (b : Bool) := TimeKernel.boundary (c.family A b 0)

theorem parallel (b : Bool) (F : Tests c.size) :
    Tendsto (J (c.restricted A b 0) F) (𝓝[>] 0) (𝓝 (c.form A b F)) :=
  (TimeKernel.convergence (c.family A b 0)).2 F

theorem together (b : Bool) (F : Tests c.size) :
    Tendsto (fun y => J (c.restricted A b y) F y) (𝓝[>] 0) (𝓝 (c.form A b F)) := by
  obtain ⟨d,B,h,e⟩ := c.uniform A b
  have q := TimeKernel.parameter (c.family A b) h e (fun _ p u => c.continuous_J A b p u)
  have z : Tendsto (fun y => (y,F)) (𝓝[>] (0:ℝ)) (𝓝 (0,F)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds tendsto_const_nhds
  have h' := q.1.tendsto q.2 z tendsto_id
  exact h'

end
end FromAxioms.OrderCut
