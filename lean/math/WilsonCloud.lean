import math.WilsonHarmonic

/-!
# Gaussian noise on a finite set of matrices

`cloud b` is the Gaussian probability measure on a finite-dimensional inner product space with
density proportional to exp(-b‖z‖²/2). It has mean zero, and ⟪u,z⟫ has second moment at most
‖u‖²/b. The noise used in `math.WilsonHarmonic` on a finite product of such spaces is the
product measure `cloudy` of independent clouds (`noise_eq`).

If F is affine in the coordinate i, the noise in this coordinate can be dropped (`drop`), and
the same holds for every set of coordinates (`drop_all`).
-/

set_option autoImplicit false

namespace Theory.WilsonCloud
open Filter Topology MeasureTheory Real Theory.WilsonHarmonic
open scoped InnerProductSpace
noncomputable section

/-! ## One Gaussian vector -/

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {b : ℝ}

variable (V) in
/-- The Gaussian probability measure with density proportional to exp(-b‖z‖²/2). -/
def cloud (b : ℝ) : Measure V := (volume : Measure V).tilted fun z => -(b/2) * ‖z‖^2

theorem base_int (hb : 0 < b) (a : ℝ) :
    Integrable fun z : V => exp (-(b/2) * ‖z‖^2) * exp (a * ‖z‖) := by
  simpa only [exp_add] using gauss_int (V := V) (c := b/2) (by positivity) a

theorem base_int' (hb : 0 < b) : Integrable fun z : V => exp (-(b/2) * ‖z‖^2) := by
  simpa using base_int (V := V) hb 0

theorem cloud_prob (hb : 0 < b) : IsProbabilityMeasure (cloud V b) :=
  isProbabilityMeasure_tilted (base_int' hb)

theorem cloud_exp (hb : 0 < b) (a : ℝ) : Integrable (fun z : V => exp (a * ‖z‖)) (cloud V b) :=
  (integrable_tilted_iff (base_int' hb) _).mpr (base_int hb a)

theorem cloud_mean (b : ℝ) (f : V → ℝ) : ∫ z, f z ∂cloud V b =
    (∫ z : V, exp (-(b/2) * ‖z‖^2))⁻¹ * ∫ z, exp (-(b/2) * ‖z‖^2) * f z := by
  rw [cloud,integral_tilted,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul]
  ring

/-- A linear function has mean zero. -/
theorem cloud_zero (b : ℝ) (L : V →ₗ[ℝ] ℝ) : ∫ z, L z ∂cloud V b = 0 := by
  have h := integral_neg_eq_self (fun z : V => exp (-(b/2) * ‖z‖^2) * L z) volume
  simp only [norm_neg,map_neg,mul_neg,integral_neg] at h
  rw [cloud_mean,show ∫ z : V, exp (-(b/2) * ‖z‖^2) * L z = 0 by linarith only [h],mul_zero]

theorem cloud_linear (hb : 0 < b) (L : V →ₗ[ℝ] ℝ) : Integrable L (cloud V b) := by
  let T := LinearMap.toContinuousLinearMap L
  refine ((cloud_exp hb 1).const_mul ‖T‖).mono' T.continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  refine (T.le_opNorm z).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [one_mul]
  linarith only [add_one_le_exp ‖z‖]

/-- The exponential moment, by completing the square. -/
theorem cloud_laplace (hb : 0 < b) (u : V) :
    ∫ z, exp ⟪u,z⟫_ℝ ∂cloud V b = exp (‖u‖^2/(2*b)) := by
  have e (z : V) : exp (-(b/2) * ‖z‖^2) * exp ⟪u,z⟫_ℝ =
      exp (‖u‖^2/(2*b)) * exp (-(b/2) * ‖z - b⁻¹ • u‖^2) := by
    rw [← exp_add,← exp_add,norm_sub_sq_real,real_inner_smul_right,real_inner_comm z,norm_smul,
      Real.norm_eq_abs,mul_pow,sq_abs]
    congr 1
    field_simp
    ring
  have p : 0 < ∫ z : V, exp (-(b/2) * ‖z‖^2) :=
    integral_exp_pos (base_int' hb)
  rw [cloud_mean]
  simp only [e]
  rw [integral_const_mul,integral_sub_right_eq_self (fun z : V => exp (-(b/2) * ‖z‖^2)),
    mul_left_comm,inv_mul_cancel₀ p.ne',mul_one]

theorem cloud_inner_exp (hb : 0 < b) (u : V) :
    Integrable (fun z : V => exp ⟪u,z⟫_ℝ) (cloud V b) :=
  (cloud_exp hb ‖u‖).mono' (by fun_prop) (Eventually.of_forall fun z => by
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
    exact real_inner_le_norm u z)

theorem cloud_sq (hb : 0 < b) (u : V) : Integrable (fun z : V => ⟪u,z⟫_ℝ^2) (cloud V b) := by
  refine ((cloud_exp hb (2*‖u‖)).const_mul 1).mono' (by fun_prop) (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),one_mul,mul_assoc,two_mul,exp_add,← sq]
  have a := abs_real_inner_le_norm u z
  have c := add_one_le_exp (‖u‖*‖z‖)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by linarith only [a,c]) 2

theorem cosh_ge (x : ℝ) : 1 + x^2/2 ≤ cosh x := by
  have a : |x/2| ≤ sinh |x/2| := self_le_sinh_iff.mpr (abs_nonneg _)
  have b := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [← abs_sinh,sq_abs,sq_abs] at b
  have c := cosh_two_mul (x/2)
  have d := cosh_sq (x/2)
  rw [show 2*(x/2) = x by ring] at c
  have e : (x/2)^2 = x^2/4 := by ring
  linarith only [b,c,d,e]

/-- The second moment in the direction u. -/
theorem cloud_var (hb : 0 < b) (u : V) : ∫ z, ⟪u,z⟫_ℝ^2 ∂cloud V b ≤ ‖u‖^2/b := by
  have hp := cloud_prob (V := V) hb
  have small (t : ℝ) (ht : 0 < t) (h1 : t^2*‖u‖^2/(2*b) ≤ 1) :
      ∫ z, ⟪u,z⟫_ℝ^2 ∂cloud V b ≤ ‖u‖^2/b + t^2*(‖u‖^2/b)^2/2 := by
    have c (z : V) : t^2 * ⟪u,z⟫_ℝ^2 ≤ exp ⟪t • u,z⟫_ℝ + exp ⟪(-t) • u,z⟫_ℝ - 2 := by
      have k := cosh_ge (t*⟪u,z⟫_ℝ)
      rw [cosh_eq] at k
      rw [real_inner_smul_left,real_inner_smul_left,neg_mul]
      linarith only [k,mul_pow t ⟪u,z⟫_ℝ 2]
    have i := integral_mono ((cloud_sq hb u).const_mul (t^2))
      (((cloud_inner_exp hb (t • u)).add (cloud_inner_exp hb ((-t) • u))).sub
        (integrable_const 2)) c
    have s : ∫ z, (exp ⟪t • u,z⟫_ℝ + exp ⟪(-t) • u,z⟫_ℝ - 2) ∂cloud V b =
        2 * exp (t^2*‖u‖^2/(2*b)) - 2 := by
      have h : Integrable (fun z : V => exp ⟪t • u,z⟫_ℝ + exp ⟪(-t) • u,z⟫_ℝ) (cloud V b) :=
        (cloud_inner_exp hb (t • u)).add (cloud_inner_exp hb ((-t) • u))
      rw [integral_sub h (integrable_const 2),integral_add (cloud_inner_exp hb _)
        (cloud_inner_exp hb _),cloud_laplace hb,cloud_laplace hb,norm_smul,norm_smul,norm_neg,
        mul_pow,Real.norm_eq_abs,sq_abs]
      simp
      ring
    have q : exp (t^2*‖u‖^2/(2*b)) ≤ 1 + t^2*‖u‖^2/(2*b) + (t^2*‖u‖^2/(2*b))^2 := by
      have a := abs_exp_sub_one_sub_id_le (x := t^2*‖u‖^2/(2*b)) (by
        rwa [abs_of_nonneg (by positivity)])
      linarith only [(abs_le.mp a).2]
    have j : t^2 * ∫ z, ⟪u,z⟫_ℝ^2 ∂cloud V b ≤ 2 * exp (t^2*‖u‖^2/(2*b)) - 2 := by
      rw [← integral_const_mul,← s]
      exact i
    have t2 : 0 < t^2 := by positivity
    refine le_of_mul_le_mul_left (j.trans ?_) t2
    have e : t^2 * (‖u‖^2/b + t^2*(‖u‖^2/b)^2/2) =
        2*(t^2*‖u‖^2/(2*b)) + 2*(t^2*‖u‖^2/(2*b))^2 := by
      field_simp
    rw [e]
    linarith only [q]
  have l : Tendsto (fun t : ℝ => ‖u‖^2/b + t^2*(‖u‖^2/b)^2/2) (𝓝[>] 0) (𝓝 (‖u‖^2/b)) := by
    have c : Continuous fun t : ℝ => ‖u‖^2/b + t^2*(‖u‖^2/b)^2/2 := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  have k : Tendsto (fun t : ℝ => t^2*‖u‖^2/(2*b)) (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun t : ℝ => t^2*‖u‖^2/(2*b) := by fun_prop
    simpa using (c.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto l ?_
  filter_upwards [self_mem_nhdsWithin,k.eventually (eventually_le_nhds one_pos)] with t ht h1
  exact small t ht h1

end

/-! ## Independent coordinates -/

section
variable {ι : Type} [Fintype ι] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {b : ℝ}

variable (ι V) in
/-- Independent Gaussian vectors. -/
def cloudy (b : ℝ) : Measure (ι → V) := Measure.pi fun _ => cloud V b

theorem cloudy_prob (hb : 0 < b) : IsProbabilityMeasure (cloudy ι V b) := by
  have := cloud_prob (V := V) hb
  unfold cloudy
  infer_instance

/-- The product has the Gaussian density. -/
theorem cloudy_tilted (hb : 0 < b) : cloudy ι V b =
    (Measure.pi fun _ : ι => (volume : Measure V)).tilted fun x => ∑ i, -(b/2) * ‖x i‖^2 := by
  have := cloud_prob (V := V) hb
  have p : 0 < ∫ z : V, exp (-(b/2) * ‖z‖^2) := integral_exp_pos (base_int' hb)
  refine Measure.pi_eq fun s hs => ?_
  rw [tilted_apply_eq_ofReal_integral' _ (MeasurableSet.univ_pi hs)]
  simp only [cloud,tilted_apply_eq_ofReal_integral' _ (hs _)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => integral_nonneg fun z => by positivity]
  congr 1
  simp only [← integral_indicator (hs _)]
  rw [← integral_fintype_prod_eq_prod,← integral_indicator (MeasurableSet.univ_pi hs)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have z : ∫ x : ι → V, exp (∑ i, -(b/2) * ‖x i‖^2) ∂Measure.pi (fun _ => volume) =
      ∏ _i : ι, ∫ z : V, exp (-(b/2) * ‖z‖^2) := by
    simp only [exp_sum]
    exact integral_fintype_prod_eq_prod fun (_ : ι) (z : V) => exp (-(b/2) * ‖z‖^2)
  by_cases h : x ∈ Set.univ.pi s
  · rw [Set.indicator_of_mem h,z,exp_sum,← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Set.indicator_of_mem (h i (Set.mem_univ i))]
  rw [Set.indicator_of_notMem h]
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hi' : x i ∉ s i := fun k => hi fun _ => k
  exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi' _)).symm

/-- The Gaussian weight on the Hilbert space sum is the product measure. -/
theorem cloud_split (hb : 0 < b) (f : PiLp 2 (fun _ : ι => V) → ℝ) :
    ∫ n : PiLp 2 (fun _ : ι => V), exp (-(2*b) * ‖n‖^2) * f ((2:ℝ) • n) =
      mass (PiLp 2 fun _ : ι => V) b * ∫ x, f (WithLp.toLp 2 x) ∂cloudy ι V b := by
  let W := PiLp 2 fun _ : ι => V
  let T : W ≃L[ℝ] ι → V := PiLp.continuousLinearEquiv 2 ℝ fun _ => V
  let μ : Measure (ι → V) := (volume : Measure W).map T
  have hμ : μ.IsAddHaarMeasure := T.isAddHaarMeasure_map volume
  let k := μ.addHaarScalarFactor (Measure.pi fun _ : ι => (volume : Measure V))
  have hk : μ = k • Measure.pi fun _ : ι => (volume : Measure V) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have n2 (x : ι → V) : ‖(WithLp.toLp 2 x : W)‖^2 = ∑ i, ‖x i‖^2 := PiLp.norm_sq_eq_of_L2 _ _
  let g (x : ι → V) : ℝ := ∑ i, -(b/2) * ‖x i‖^2
  let Z := ∫ x, exp (g x) ∂Measure.pi fun _ : ι => (volume : Measure V)
  have hZ : 0 < Z := by
    refine integral_exp_pos ?_
    simp only [g,exp_sum]
    exact Integrable.fintype_prod fun _ => base_int' hb
  have c := cloudy_tilted (ι := ι) (V := V) hb
  have key (f : W → ℝ) : ∫ m : W, exp (-(b/2) * ‖m‖^2) * f m =
      (k:ℝ) * Z * ∫ x, f (WithLp.toLp 2 x) ∂cloudy ι V b := by
    have a : ∫ m : W, exp (-(b/2) * ‖m‖^2) * f m =
        ∫ x, exp (g x) * f (WithLp.toLp 2 x) ∂μ := by
      have h := (T.toHomeomorph.measurableEmbedding.integral_map (μ := (volume : Measure W))
        fun x => exp (g x) * f (WithLp.toLp 2 x))
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun m => ?_)) h.symm
      change _ = exp (g (WithLp.ofLp m)) * f m
      simp only [g,← Finset.mul_sum]
      rw [← n2]
    rw [a,hk,integral_smul_nnreal_measure,c,integral_tilted,NNReal.smul_def,smul_eq_mul,mul_assoc]
    refine congrArg (fun t : ℝ => (k:ℝ) * t) ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change exp (g x) * f (WithLp.toLp 2 x) = Z * ((exp (g x) / Z) * f (WithLp.toLp 2 x))
    field_simp
  have scale (f : W → ℝ) : ∫ n : W, exp (-(2*b) * ‖n‖^2) * f ((2:ℝ) • n) =
      |((2:ℝ)^Module.finrank ℝ W)⁻¹| * ((k:ℝ) * Z * ∫ x, f (WithLp.toLp 2 x) ∂cloudy ι V b) := by
    have q := Measure.integral_comp_smul (volume : Measure W)
      (fun m : W => exp (-(b/2) * ‖m‖^2) * f m) (2:ℝ)
    rw [smul_eq_mul] at q
    rw [← key,← q]
    refine integral_congr_ae (Eventually.of_forall fun n => ?_)
    dsimp only
    rw [norm_smul,mul_pow]
    norm_num
    left
    ring
  have hp := cloudy_prob (ι := ι) (V := V) hb
  have one := scale fun _ => 1
  simp only [mul_one,integral_const,probReal_univ,smul_eq_mul] at one
  rw [scale,mass,one]
  ring

variable [DecidableEq ι]

/-- One coordinate can be drawn again. -/
theorem redraw (hb : 0 < b) (i : ι) : MeasurePreserving
    (fun p : (ι → V) × V => Function.update p.1 i p.2)
    ((cloudy ι V b).prod (cloud V b)) (cloudy ι V b) := by
  have := cloud_prob (V := V) hb
  have := cloudy_prob (ι := ι) (V := V) hb
  have m : Measurable fun p : (ι → V) × V => Function.update p.1 i p.2 := by
    refine measurable_pi_iff.mpr fun j => ?_
    by_cases h : j = i
    · subst h
      simpa using measurable_snd
    simp only [Function.update_of_ne h]
    exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨m,(Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m (MeasurableSet.univ_pi hs)]
  have e : (fun p : (ι → V) × V => Function.update p.1 i p.2) ⁻¹' Set.univ.pi s =
      Set.univ.pi (Function.update s i Set.univ) ×ˢ s i := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_true_left,Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_,by simpa using h i⟩
      by_cases k : j = i
      · subst k; simp
      simpa [Function.update_of_ne k] using h j
    rintro ⟨h,k⟩ j
    by_cases l : j = i
    · subst l; simpa using k
    simpa [Function.update_of_ne l] using h j
  rw [e,Measure.prod_prod,cloudy,Measure.pi_pi,← Finset.prod_erase_mul Finset.univ
      (fun j => cloud V b (Function.update s i Set.univ j)) (Finset.mem_univ i),
    ← Finset.prod_erase_mul Finset.univ (fun j => cloud V b (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self,measure_univ,mul_one]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Continuous with at most exponential growth. -/
def Mild {F : Type} [NormedAddCommGroup F] (f : (ι → V) → F) : Prop :=
  Continuous f ∧ ∃ C a : ℝ, 0 ≤ C ∧ 0 ≤ a ∧ ∀ x, ‖f x‖ ≤ C * exp (a * ∑ i, ‖x i‖)

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [DecidableEq ι] in
theorem Mild.inner {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f g : (ι → V) → F} (hf : Mild f) (hg : Mild g) : Mild fun x => ⟪f x,g x⟫_ℝ := by
  obtain ⟨cf,C,a,hC,ha,bf⟩ := hf
  obtain ⟨cg,D,c,hD,hc,bg⟩ := hg
  refine ⟨cf.inner cg,C*D,a+c,by positivity,by positivity,fun x => ?_⟩
  refine (abs_real_inner_le_norm _ _).trans ((mul_le_mul (bf x) (bg x) (norm_nonneg _)
    (by positivity)).trans_eq ?_)
  rw [add_mul,exp_add]
  ring

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [DecidableEq ι] in
theorem Mild.const {F : Type} [NormedAddCommGroup F] (c : F) : Mild fun _ : ι → V => c :=
  ⟨continuous_const,‖c‖,0,norm_nonneg _,le_rfl,fun x => by simp⟩

omit [DecidableEq ι] in
theorem Mild.int {F : Type} [NormedAddCommGroup F] {f : (ι → V) → F}
    [SecondCountableTopologyEither (ι → V) F] (h : Mild f) (hb : 0 < b) :
    Integrable f (cloudy ι V b) := by
  obtain ⟨c,C,a,_,_,k⟩ := h
  have := cloud_prob (V := V) hb
  have i : Integrable (fun x : ι → V => exp (a * ∑ i, ‖x i‖)) (cloudy ι V b) := by
    simp only [Finset.mul_sum,exp_sum]
    exact Integrable.fintype_prod fun _ => cloud_exp hb a
  exact (i.const_mul C).mono' c.aestronglyMeasurable (Eventually.of_forall k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [Fintype ι] in
/-- F is affine in the coordinate i. -/
def Affine (i : ι) (f : (ι → V) → ℝ) : Prop :=
  ∀ x, ∃ (c : ℝ) (L : V →ₗ[ℝ] ℝ), ∀ z, f (Function.update x i z) = c + L z

/-- The mean over one redrawn coordinate. -/
theorem redraw_mean (hb : 0 < b) (i : ι) {f : (ι → V) → ℝ} (h : Mild f) :
    ∫ x, f x ∂cloudy ι V b = ∫ x, ∫ z, f (Function.update x i z) ∂cloud V b ∂cloudy ι V b := by
  have := cloud_prob (V := V) hb
  have := cloudy_prob (ι := ι) (V := V) hb
  have r := redraw (V := V) hb i
  have j : Integrable (fun p : (ι → V) × V => f (Function.update p.1 i p.2))
      ((cloudy ι V b).prod (cloud V b)) := r.integrable_comp_of_integrable (h.int hb)
  rw [← integral_prod (fun p : (ι → V) × V => f (Function.update p.1 i p.2)) j]
  have e := integral_map (μ := (cloudy ι V b).prod (cloud V b)) r.measurable.aemeasurable
    (f := f) h.1.aestronglyMeasurable
  rwa [r.map_eq] at e

/-- Noise in a coordinate in which F is affine does not change the mean. -/
theorem drop (hb : 0 < b) {i : ι} {f : (ι → V) → ℝ} (h : Mild f) (a : Affine i f) :
    ∫ x, f x ∂cloudy ι V b = ∫ x, f (Function.update x i 0) ∂cloudy ι V b := by
  have := cloud_prob (V := V) hb
  rw [redraw_mean hb i h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  obtain ⟨c,L,e⟩ := a x
  simp only [e]
  rw [integral_add (integrable_const c) (cloud_linear hb L),cloud_zero,integral_const,
    probReal_univ,one_smul,map_zero]

/-- The noise restricted to the coordinates in S. -/
def mask (S : Finset ι) (x : ι → V) : ι → V := fun i => if i ∈ S then x i else 0

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mask_univ (x : ι → V) : mask Finset.univ x = x := by funext i; simp [mask]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [Fintype ι] in
theorem mask_empty (x : ι → V) : mask ∅ x = 0 := by funext i; simp [mask]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem Mild.mask {F : Type} [NormedAddCommGroup F] {f : (ι → V) → F} (h : Mild f)
    (S : Finset ι) : Mild fun x => f (mask S x) := by
  obtain ⟨c,C,a,hC,ha,k⟩ := h
  refine ⟨c.comp (continuous_pi fun i => ?_),C,a,hC,ha,fun x => (k _).trans ?_⟩
  · unfold WilsonCloud.mask
    split_ifs
    · exact continuous_apply i
    exact continuous_const
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun i _ => ?_) ha)) hC
  unfold WilsonCloud.mask
  split_ifs
  · exact le_rfl
  simp

/-- Only the noise in S matters if F is affine in every other coordinate. -/
theorem drop_all (hb : 0 < b) (S : Finset ι) {f : (ι → V) → ℝ} (h : Mild f)
    (a : ∀ i ∉ S, Affine i f) :
    ∫ x, f x ∂cloudy ι V b = ∫ x, f (mask S x) ∂cloudy ι V b := by
  suffices k : ∀ T : Finset ι, Disjoint T S →
      ∫ x, f x ∂cloudy ι V b = ∫ x, f (mask Tᶜ x) ∂cloudy ι V b by
    simpa using k Sᶜ disjoint_compl_left
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; simp only [Finset.compl_empty,mask_univ]
  | insert i T hi ih =>
    intro d
    rw [Finset.disjoint_insert_left] at d
    rw [ih d.2,drop hb (i := i) (h.mask Tᶜ) fun x => ?_]
    · refine integral_congr_ae (Eventually.of_forall fun x => congrArg f (funext fun j => ?_))
      by_cases k : j = i
      · subst k; simp [mask]
      simp [mask,k]
    obtain ⟨c,L,e⟩ := a i d.1 (mask Tᶜ x)
    refine ⟨c,L,fun z => ?_⟩
    rw [← e]
    refine congrArg f (funext fun j => ?_)
    by_cases k : j = i
    · subst k; simp [mask,hi]
    simp [mask,k]

end

end
end Theory.WilsonCloud
