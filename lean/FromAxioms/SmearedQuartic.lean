import FromAxioms.GaussianVectors

/-!
# Finite sums of normally ordered fourth powers of field averages

The normal ordering changes with the cutoff. Adjoin the variances as
deterministic coordinates before testing weak convergence.
-/
namespace FromAxioms.SmearedQuartic
open Filter Topology MeasureTheory ProbabilityTheory Finset
open GaussianVectors (Vec vector continuum samples)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open BulkDistribution (Test)
open QuarticLattice (Space law)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I : Type} [Fintype I] {m : ℝ}

def diag (m : ℝ) (f : I → Test) (n : ℕ) (i : I) := Var[field (f i) n; law n m]

def renorm (hm : 1 ≤ m) (f : I → Test) (i : I) :=
  FreeKernel.covariance hm (f i) (f i)

omit [Fintype I] in
theorem counters (hm : 1 ≤ m) (f : I → Test) (R : Rotation) :
    Tendsto (diag m (fun i => pull R (f i))) atTop (𝓝 (renorm hm f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h := FreeKernel.rotated hm R (f i) (f i)
  exact h.congr' (Eventually.of_forall fun n =>
    covariance_self (field (pull R (f i)) n).measurable.aemeasurable)

def values (f : I → Test) (n : ℕ) := vector (fun i => field (f i) n)

omit [Fintype I] in
theorem value (f : I → Test) (n : ℕ) (x : Space n) (i : I) :
    values f n x i = field (f i) n x := rfl

theorem freeze (ν : ProbabilityMeasure (Vec I)) (c : I → ℝ)
    (F : (Vec I × (I → ℝ)) →ᵇ ℝ) :
    (∫ z, F z ∂(ν.prod (diracProba c) : Measure (Vec I × (I → ℝ)))) =
      ∫ x, F (x,c) ∂(ν : Measure (Vec I)) := by
  rw [ProbabilityMeasure.toMeasure_prod]
  change (∫ z, F z ∂(ν : Measure (Vec I)).prod (Measure.dirac c)) = _
  rw [Measure.prod_dirac,integral_map (by fun_prop) F.continuous.aestronglyMeasurable]

theorem vary (hm : 1 ≤ m) (f : I → Test) (R : Rotation)
    (F : (Vec I × (I → ℝ)) →ᵇ ℝ) :
    let g := fun i => pull R (f i)
    Tendsto (fun n => ∫ x, F (values g n x,diag m g n) ∂law n m) atTop
      (𝓝 (∫ x, F (x,renorm hm f) ∂(continuum hm f : Measure (Vec I)))) := by
  intro g
  have d := continuous_diracProba.continuousAt.tendsto.comp (counters hm f R)
  have c : Tendsto (fun n => (samples m g n).prod (diracProba (diag m g n))) atTop
      (𝓝 ((continuum hm f).prod (diracProba (renorm hm f)))) :=
    ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
      ((GaussianVectors.rotated hm f R).prodMk_nhds d)
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp c F
  simp_rw [freeze] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  change (∫ y, F (y,diag m g n) ∂(law n m).map (values g n)) = _
  exact integral_map (values g n).measurable.aemeasurable
    (F.continuous.comp (continuous_id.prodMk (continuous_const (y := diag m g n)))).aestronglyMeasurable

end
end FromAxioms.SmearedQuartic

namespace FromAxioms.SmearedQuartic
open Filter Topology MeasureTheory ProbabilityTheory Finset
open GaussianVectors (Vec vector continuum samples)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open BulkDistribution (Test)
open QuarticLattice (Space law)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I : Type} [Fintype I] {m : ℝ}

def density (w c : I → ℝ) (x : Vec I) :=
  Real.exp (-(∑ i, w i * wick (c i) (x i)))

def ceiling (w c : I → ℝ) := Real.exp (∑ i, w i * (6 * c i ^ 2))

theorem upper {w : I → ℝ} (hw : 0 ≤ w) (c : I → ℝ) (x : Vec I) :
    density w c x ≤ ceiling w c := by
  rw [density,ceiling,Real.exp_le_exp,← sum_neg_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (neg_le.mp (GaussianVertex.lower _ _)) (hw i)

theorem cont (w : I → ℝ) : Continuous (fun z : Vec I × (I → ℝ) => density w z.2 z.1) := by
  unfold density wick
  fun_prop

def clipped (w : I → ℝ) {K : ℝ} (p : 0 < K) (F : Vec I →ᵇ ℝ) :
    (Vec I × (I → ℝ)) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun z => min K (density w z.2 z.1) * F z.1,
      (continuous_const.min (cont w)).mul (F.continuous.comp continuous_fst)⟩
    (K * ‖F‖ + K * ‖F‖) (by
      have b (x : Vec I × (I → ℝ)) : ‖min K (density w x.2 x.1) * F x.1‖ ≤ K * ‖F‖ := by
        have h : 0 < density w x.2 x.1 := Real.exp_pos _
        rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (le_min p.le h.le)]
        exact mul_le_mul (min_le_left _ _) (F.norm_coe_le_norm _) (norm_nonneg _) p.le
      intro x y
      exact (dist_le_norm_add_norm _ _).trans (add_le_add (b x) (b y)))

theorem clipped_limit (hm : 1 ≤ m) (f : I → Test) (R : Rotation)
    (w : I → ℝ) {K : ℝ} (p : 0 < K) (F : Vec I →ᵇ ℝ) :
    let g := fun i => pull R (f i)
    Tendsto (fun n => ∫ x, min K (density w (diag m g n) (values g n x)) *
      F (values g n x) ∂law n m) atTop
      (𝓝 (∫ x, min K (density w (renorm hm f) x) * F x ∂(continuum hm f : Measure (Vec I)))) :=
  vary hm f R (clipped w p F)

end
end FromAxioms.SmearedQuartic

namespace FromAxioms.SmearedQuartic
open Filter Topology MeasureTheory ProbabilityTheory Finset
open GaussianVectors (Vec vector continuum samples)
open GreenLimit (Rotation)
open FreeKernel (field pull)
open BulkDistribution (Test)
open QuarticLattice (Space law)
open GaussianVertex (wick)
open scoped BoundedContinuousFunction
noncomputable section
variable {I : Type} [Fintype I] {m : ℝ}

def lattice (m : ℝ) (f : I → Test) (w : I → ℝ) (F : Vec I →ᵇ ℝ) (n : ℕ) :=
  ∫ x, density w (diag m f n) (values f n x) * F (values f n x) ∂law n m

def integral (hm : 1 ≤ m) (f : I → Test) (w : I → ℝ) (F : Vec I →ᵇ ℝ) :=
  ∫ x, density w (renorm hm f) x * F x ∂(continuum hm f : Measure (Vec I))

theorem raw_limit (hm : 1 ≤ m) (f : I → Test) (R : Rotation)
    {w : I → ℝ} (hw : 0 ≤ w) (F : Vec I →ᵇ ℝ) :
    Tendsto (lattice m (fun i => pull R (f i)) w F) atTop (𝓝 (integral hm f w F)) := by
  let c := renorm hm f
  let K := ceiling w c + 1
  have b : ceiling w c < K := lt_add_one _
  have p : 0 < K := lt_trans (Real.exp_pos _) b
  have e (x : Vec I) : min K (density w (renorm hm f) x) = density w (renorm hm f) x :=
    min_eq_right ((upper hw _ _).trans b.le)
  have h := clipped_limit hm f R w p F
  dsimp only at h
  simp_rw [e] at h
  have d : Continuous (ceiling w) := by unfold ceiling; fun_prop
  have v := d.continuousAt.tendsto.comp (counters hm f R)
  refine h.congr' ?_
  filter_upwards [v.eventually (gt_mem_nhds b)] with n hn
  apply integral_congr_ae
  exact Eventually.of_forall fun x => congrArg (· * F _)
    (min_eq_right ((upper hw _ _).trans (le_of_lt hn)))

theorem positive (hm : 1 ≤ m) (f : I → Test) {w : I → ℝ} (hw : 0 ≤ w) :
    0 < integral hm f w 1 := by
  let μ := (continuum hm f : Measure (Vec I))
  let c := renorm hm f
  have a : Integrable (density w c) μ := by
    have d : Continuous (density w c) := by unfold density wick; fun_prop
    refine (integrable_const (ceiling w c)).mono' d.aestronglyMeasurable ?_
    refine Eventually.of_forall fun x => ?_
    have p : 0 < density w c x := Real.exp_pos _
    rw [Real.norm_eq_abs,abs_of_pos p]
    exact upper hw _ _
  have z : Function.support (density w c) = Set.univ :=
    Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
  change 0 < ∫ x, density w c x * 1 ∂μ
  simp_rw [mul_one]
  have q : 0 ≤ density w c := fun _ => (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg q a,z]
  simp

def mean (m : ℝ) (f : I → Test) (w : I → ℝ) (F : Vec I →ᵇ ℝ) (n : ℕ) :=
  lattice m f w F n / lattice m f w 1 n

/-- For a finite interaction with nonnegative weights, rotating the probes
and vertices together gives a common normalized limit. Indices of zero
weight are pure observation channels. -/
theorem rotated (hm : 1 ≤ m) (f : I → Test) (R : Rotation)
    {w : I → ℝ} (hw : 0 ≤ w) (F : Vec I →ᵇ ℝ) :
    Tendsto (mean m (fun i => pull R (f i)) w F) atTop
      (𝓝 (integral hm f w F / integral hm f w 1)) :=
  (raw_limit hm f R hw F).div (raw_limit hm f R hw 1) (positive hm f hw).ne'

end
end FromAxioms.SmearedQuartic
