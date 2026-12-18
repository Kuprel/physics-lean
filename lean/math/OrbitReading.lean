import math.InterferenceReadout
import Mathlib

/-!
# A single reading detects continuity of an isometric action

Choose a point of a countable dense sequence with geometric probabilities
and measure its displacement with a binary detector. Measurability of
the average response already forces continuity of every orbit. The action
itself is not assumed measurable. The proof uses separability of the
set of configurations and the difference-set theorem for Lebesgue measure.
-/
namespace Theory.OrbitReading
noncomputable section
open Set Filter Topology MeasureTheory

def click (d : ℝ) : ℝ := d^2 / (d^2 + 1)

theorem born (d : ℝ) : click d = InterferenceReadout.read d 0 true := by
  have e := InterferenceReadout.total d 0
  rw [Fintype.sum_bool,InterferenceReadout.reference_value] at e
  simp only [InterferenceReadout.reference,Matrix.cons_val_zero,add_zero,
    Complex.normSq_ofReal,← sq] at e
  rw [eq_sub_of_add_eq e]
  unfold click
  have h : 0 < d^2+1 := by positivity
  field_simp
  ring

theorem click_range (d : ℝ) : click d ∈ Icc (0:ℝ) 1 := by
  rw [born]
  exact InterferenceReadout.range _ _ _

theorem click_lt {d e : ℝ} (he : 0 < e) : click d < click e → d < e := by
  rw [click,click,div_lt_div_iff₀ (by positivity) (by positivity)]
  intro h
  by_contra! hn
  nlinarith [sq_le_sq' (by linarith : -d ≤ e) hn]

def weight (n : ℕ) : ℝ := (1 / 2 : ℝ)^n * (1 / 2)

theorem weight_pos (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem weights : Summable weight :=
  (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _

theorem weight_total : ∑' n, weight n = 1 := by
  simp only [weight,tsum_mul_right,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)]
  norm_num

variable {E : Type*} [MetricSpace E]

def contrast (x y : ℕ → E) := ∑' n, weight n * click (dist (x n) (y n))

private theorem bound (n : ℕ) (d : ℝ) : ‖weight n * click d‖ ≤ weight n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_pos _).le (click_range d).1)]
  exact mul_le_of_le_one_right (weight_pos n).le (click_range d).2

theorem series (x y : ℕ → E) : Summable (fun n => weight n * click (dist (x n) (y n))) :=
  Summable.of_norm_bounded weights fun n => bound n _

theorem contrast_range (x y : ℕ → E) : contrast x y ∈ Icc (0:ℝ) 1 := by
  refine ⟨tsum_nonneg fun n => mul_nonneg (weight_pos _).le (click_range _).1,?_⟩
  exact ((series x y).tsum_le_tsum (fun n =>
    mul_le_of_le_one_right (weight_pos n).le (click_range _).2) weights).trans_eq weight_total

theorem continuous_contrast :
    Continuous (fun z : (ℕ → E) × (ℕ → E) => contrast z.1 z.2) := by
  apply continuous_tsum _ weights
  · exact fun n _ => bound n _
  · intro n
    unfold click
    fun_prop (disch := intro x; positivity)

theorem contrast_self (x : ℕ → E) : contrast x x = 0 := by
  simp [contrast,click]

theorem single {x y : ℕ → E} (n : ℕ) {e : ℝ} (he : 0 < e)
    (h : contrast x y < weight n * click e) : dist (x n) (y n) < e :=
  click_lt he (lt_of_mul_lt_mul_left
    (((series x y).le_tsum n (fun _ _ => mul_nonneg (weight_pos _).le
       (click_range _).1)).trans_lt h) (weight_pos n).le)

def reading (U : ℝ → E → E) (p : ℕ → E) (t : ℝ) : ℝ :=
  contrast (U t ∘ p) p

variable {U : ℝ → E → E}

theorem continuous_reading (h : ∀ x, Continuous (fun t => U t x)) (p : ℕ → E) :
    Continuous (reading U p) :=
  continuous_contrast.comp ((continuous_pi (fun i => h (p i))).prodMk continuous_const)

variable [SecondCountableTopology E]

/-- The image in the countable product is separable even if the map
from times to configurations is completely discontinuous. -/
theorem cover (u : ℝ → ℕ → E) {δ : ℝ} (pos : 0 < δ) :
    ∃ r : ℕ → ℝ, ∀ t, ∃ n, contrast (u t) (u (r n)) < δ := by
  let _ : Nonempty (range u) := ⟨⟨u 0,mem_range_self 0⟩⟩
  choose r hr using fun n => (TopologicalSpace.denseSeq (range u) n).property
  refine ⟨r,fun t => ?_⟩
  have c : Continuous (fun x : range u => contrast (u t) x.val) :=
    continuous_contrast.comp (continuous_const.prodMk continuous_subtype_val)
  obtain ⟨n,h⟩ := (TopologicalSpace.denseRange_denseSeq (range u)).exists_mem_open
    (isOpen_lt c (continuous_const (y := δ))) ⟨⟨u t,mem_range_self t⟩,
       (contrast_self (u t)).trans_lt pos⟩
  exact ⟨n,by rw [hr]; exact h⟩

omit [SecondCountableTopology E] in
theorem relative (iso : ∀ t, Isometry (U t))
    (add : ∀ s t x, U (s+t) x = U s (U t x)) (t u : ℝ) (x : E) :
    dist (U (t-u) x) x = dist (U t x) (U u x) := by
  have e := (iso u).dist_eq (U (t-u) x) x
  rw [← add,add_sub_cancel] at e
  exact e.symm

/-- A countable cover has a member of positive measure. Its difference
set supplies a neighborhood on which the chosen vector moves little. -/
theorem small_time (iso : ∀ t, Isometry (U t))
    (add : ∀ s t x, U (s+t) x = U s (U t x))
    {p : ℕ → E} (m : Measurable (reading U p)) (i : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝 (0:ℝ), dist (U t (p i)) (p i) < ε := by
  let δ := weight i * click (ε / 2)
  have pos : 0 < δ := mul_pos (weight_pos _) (by unfold click; positivity)
  obtain ⟨r,covers⟩ := cover (fun t => U t ∘ p) pos
  let S := fun n => {t | reading U p (t - r n) < δ}
  have eq (t u : ℝ) : reading U p (t-u) = contrast (U t ∘ p) (U u ∘ p) := by
    simp only [reading,contrast,Function.comp_apply,relative iso add]
  have union : ⋃ n, S n = univ := by
    apply eq_univ_of_forall
    intro t
    obtain ⟨n,h⟩ := covers t
    exact mem_iUnion.mpr ⟨n,by change reading U p (t - r n) < δ; rw [eq]; exact h⟩
  obtain ⟨n,hn⟩ : ∃ n, 0 < volume (S n) := by
    by_contra! h
    have hz : volume (⋃ n, S n) = 0 :=
      measure_iUnion_null_iff.mpr fun n => nonpos_iff_eq_zero.mp (h n)
    rw [union] at hz
    exact (isOpen_univ.measure_pos volume univ_nonempty).ne' hz
  have hm : MeasurableSet (S n) :=
    measurableSet_lt (m.comp (measurable_id.sub measurable_const)) measurable_const
  have near (t : ℝ) (h : t ∈ S n) : dist (U t (p i)) (U (r n) (p i)) < ε / 2 := by
    change reading U p (t - r n) < δ at h
    rw [eq] at h
    exact single i (half_pos he) h
  filter_upwards [Measure.sub_mem_nhds_zero_of_addHaar_pos volume (S n) hm hn] with t ht
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_sub.mp ht
  rw [relative iso add]
  exact (dist_triangle_right _ _ (U (r n) (p i))).trans_lt
    ((add_lt_add (near u hu) (near v hv)).trans_eq (add_halves ε))

omit [SecondCountableTopology E] in
/-- Small displacements at the identity on a dense set give uniform
continuity of every orbit. No countability is required here. -/
theorem uniform_of_dense {ι : Type*} (iso : ∀ t, Isometry (U t))
    (add : ∀ s t x, U (s+t) x = U s (U t x))
    {p : ι → E} (dense : DenseRange p)
    (near : ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝 (0:ℝ), dist (U t (p i)) (p i) < ε)
    (x : E) : UniformContinuous (fun t => U t x) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε he
  obtain ⟨i,hi⟩ := dense.exists_dist_lt x (show 0 < ε/3 by positivity)
  obtain ⟨δ,hδ,bound⟩ := Metric.mem_nhds_iff.mp (near i (ε/3) (by positivity))
  refine ⟨δ,hδ,fun t s hts => ?_⟩
  have ht : dist (U (t-s) (p i)) (p i) < ε / 3 := bound (show t-s ∈ Metric.ball (0:ℝ) δ by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hts)
  rw [relative iso add] at ht
  have a := dist_triangle (U t x) (U t (p i)) (U s x)
  have b := dist_triangle (U t (p i)) (U s (p i)) (U s x)
  rw [(iso t).dist_eq] at a
  rw [(iso s).dist_eq,dist_comm (p i)] at b
  linarith

theorem measurable_iff (iso : ∀ t, Isometry (U t))
    (add : ∀ s t x, U (s+t) x = U s (U t x))
    {p : ℕ → E} (dense : DenseRange p) :
    Measurable (reading U p) ↔ ∀ x, Continuous (fun t => U t x) := by
  refine ⟨fun m x => ?_,fun h => (continuous_reading h p).measurable⟩
  exact (uniform_of_dense iso add dense (fun i _ he => small_time iso add m i he) x).continuous

end
end Theory.OrbitReading
