import math.ColumnVariance
import math.ReducedColumn

/-!
# Fluctuations of the reduced entropy of a Haar-random pure state

Sample an array of independent complex Gaussian entries, then divide by
the Euclidean norm. The law of the resulting unit vector is invariant
under all unitaries. Work in nats throughout.
-/
namespace Theory.HaarEntropy
open MeasureTheory ProbabilityTheory Real Filter ReducedColumn
open scoped Topology
noncomputable section

section Moments
variable {X J : Type} [Fintype J] [MeasurableSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {q : X → ℝ}
local notation "law" => Measure.pi (fun _ : J => μ)
local notation "d" => (Fintype.card J : ℝ)

theorem columns (hq : MemLp q 2 μ) : MemLp (fun x : J → X => ∑ j, q (x j)) 2 law :=
  memLp_finsetSum _ fun j _ => hq.comp_measurePreserving (measurePreserving_eval _ j)

theorem average (hi : Integrable q μ) :
    (∫ x, ∑ j, q (x j) ∂law) = d * ∫ z, q z ∂μ := by
  have e (j : J) := measurePreserving_eval (fun _ => μ) j
  rw [integral_finsetSum _ (f := fun j (x : J → X) => q (x j)) (fun j _ => ((e j).integrable_comp hi.aestronglyMeasurable).2 hi)]
  simp_rw [show ∀ j : J, (∫ x, q (x j) ∂law) = ∫ z, q z ∂μ from
    fun j => ColumnVariance.average (e j) hi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

theorem centered (hq : MemLp q 2 μ) :
    (∫ x, ((∑ j, q (x j)) - d * ∫ z, q z ∂μ)^2 ∂law) ≤
      d * ∫ z, q z ^ 2 ∂μ := by
  have h := variance_sum_pi (μ := fun _ : J => μ) (X := fun _ => q) fun _ => hq
  rw [show (∑ i : J, fun x : J → X => q (x i)) = fun x => ∑ i, q (x i) by
        ext; simp,variance_eq_integral (columns hq).aemeasurable,
      average (hq.integrable (by norm_num)),Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
      variance_eq_sub hq] at h
  rw [h]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) (by positivity)

theorem second (hq : MemLp q 2 μ) :
    (∫ x, (∑ j, q (x j))^2 ∂law) ≤ d^2 * ∫ z, q z ^ 2 ∂μ := by
  have p (j : J) := measurePreserving_eval (fun _ => μ) j
  have int : Integrable (fun x : J → X => ∑ j, q (x j)^2) law :=
    integrable_finsetSum _ fun j _ => (hq.comp_measurePreserving (p j)).integrable_sq
  have e (x : J → X) : (∑ j, q (x j))^2 ≤ d * ∑ j, q (x j)^2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : J => (1:ℝ)) (fun j => q (x j))
  have b := integral_mono (columns hq).integrable_sq (int.const_mul d) e
  rw [integral_const_mul,average hq.integrable_sq,← mul_assoc,← sq] at b
  exact b
end Moments

def entry (z : ℂ) := ‖z‖^2

theorem moment : MemLp entry 2 (stdGaussian ℂ) := by
  refine (memLp_two_iff_integrable_sq (by unfold entry; fun_prop)).2 ?_
  have h : MemLp id (↑(4:ℕ)) (stdGaussian ℂ) :=
    IsGaussian.memLp_id _ _ (by simp)
  simpa only [entry,← pow_mul,id_eq] using h.integrable_norm_pow (by norm_num)

theorem diffuse : NullSingletonClass (stdGaussian ℂ) := by
  apply IsGaussian.nullSingletonClass
  intro z e
  have h := variance_dual_stdGaussian Complex.reCLM
  rw [e,variance_dirac] at h
  have nz : Complex.reCLM ≠ 0 := fun he => by
    have r := DFunLike.congr_fun he (1:ℂ)
    simp at r
  exact (pow_pos (norm_pos_iff.mpr nz) 2).ne h

variable (M I : Type) [Fintype M] [Fintype I]
def column := Measure.pi (fun _ : M => stdGaussian ℂ)
def samples := Measure.pi (fun _ : I => column M)

instance : IsProbabilityMeasure (column M) := by unfold column; infer_instance
instance : IsProbabilityMeasure (samples M I) := by unfold samples; infer_instance

local notation "m" => (Fintype.card M : ℝ)
local notation "n" => (Fintype.card I : ℝ)
local notation "data" => I → M → ℂ

theorem column_moment : MemLp (weight (M := M)) 2 (column M) := columns moment

variable [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I]
omit [Nonempty I] in
theorem comparison :
    Var[entropy; samples M I] ≤
      2 * ∫ x, ∑ j, (entropy x - entropy (erase j x))^2 ∂samples M I := by
  have h : MemLp entropy 2 (samples M I) := MemLp.of_bound
    measurable_entropy.aestronglyMeasurable (log m) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (range x).1]; exact (range x).2)
  apply ColumnVariance.deletion (column M) h (fun j x => entropy (erase j x))
  · intro j
    have me : Measurable (erase (M := M) j) :=
      Measurable.of_eval fun i => by
        by_cases e : i = j
        · simp [erase,e,measurable_const]
        simpa [erase,e] using (measurable_pi_apply i (X := fun _ : I => M → ℂ))
    refine MemLp.of_bound (measurable_entropy.comp me).aestronglyMeasurable (log m)
      (ae_of_all _ fun x => ?_)
    change ‖entropy (erase j x)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (range _).1]
    exact (range _).2
  intro i x y hxy
  apply congrArg entropy
  funext j
  by_cases e : j = i
  · simp [erase,e]
  simp [erase,e,hxy j e]

open WithLp NormedSpace
omit [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I] in
theorem gaussian_pi {J E : Type} [Fintype J] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    MeasurePreserving (toLp 2) (Measure.pi fun _ : J => stdGaussian E)
      (stdGaussian (PiLp 2 fun _ : J => E)) := by
  refine ⟨(MeasurableEquiv.toLp 2 _).measurable,?_⟩
  apply Measure.ext_of_charFun
  ext t
  simp_rw [charFun_stdGaussian,charFun_pi,charFun_stdGaussian,← Complex.exp_sum,
    ← Complex.ofReal_pow,PiLp.norm_sq_eq_of_L2 (fun _ : J => E)]
  simp [Finset.sum_div,neg_div]

abbrev Space := PiLp 2 fun _ : I => EuclideanSpace ℂ M

def pack (x : data) : Space M I := toLp 2 (fun i => toLp 2 (x i))
omit [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I] in
theorem array_gaussian :
    MeasurePreserving (pack M I) (samples M I) (stdGaussian (Space M I)) := by
  exact gaussian_pi.comp (measurePreserving_pi _ (fun _ : I => stdGaussian (EuclideanSpace ℂ M))
    (f := fun _ => toLp 2) fun _ => gaussian_pi)

def direction (x : data) := normalize (pack M I x)

def haar := (samples M I).map (direction M I)
omit [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I] in
theorem direction_measurable : Measurable (direction M I) := by
  have h := (array_gaussian M I).measurable
  have line {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
      [BorelSpace E] [SecondCountableTopology E] : Measurable fun v : E => ‖v‖⁻¹ • v :=
    measurable_norm.inv.smul measurable_id
  exact line.comp h

instance : IsProbabilityMeasure (haar M I) :=
  by unfold haar; infer_instance
omit [DecidableEq M] [DecidableEq I] in
theorem on_sphere : ∀ᵐ z ∂haar M I, ‖z‖ = 1 := by
  apply (ae_map_iff (direction_measurable M I).aemeasurable
    (measurableSet_eq_fun measurable_norm measurable_const)).2
  let i := Classical.arbitrary I
  let j := Classical.arbitrary M
  have := diffuse
  have h : MeasurePreserving (fun x : data => x i j) (samples M I) (stdGaussian ℂ) :=
    (measurePreserving_eval (fun _ : M => stdGaussian ℂ) j).comp
      (measurePreserving_eval (fun _ : I => column M) i)
  filter_upwards [h.quasiMeasurePreserving.ae ((stdGaussian ℂ).ae_ne 0)] with x hx
  apply norm_normalize_eq_one_iff.mpr
  intro e
  exact hx (congrArg (fun z : Space M I => z i j) e)
omit [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I] in
/-- Orthogonal invariance, in particular invariance under every unitary. -/
theorem invariant (U : Space M I ≃ₗᵢ[ℝ] Space M I) :
    (haar M I).map U = haar M I := by
  have hm : Measurable (normalize : Space M I → Space M I) := by
    unfold NormedSpace.normalize; fun_prop
  have h : haar M I = (stdGaussian (Space M I)).map NormedSpace.normalize := by
    rw [← (array_gaussian M I).map_eq,Measure.map_map hm (array_gaussian M I).measurable]
    rfl
  rw [h,Measure.map_map U.continuous.measurable hm,
      show (U ∘ NormedSpace.normalize) = NormedSpace.normalize ∘ U by funext x; simp [NormedSpace.normalize],
      ← Measure.map_map hm U.continuous.measurable,stdGaussian_map]
omit [Nonempty M] [Nonempty I] [DecidableEq M] [DecidableEq I] in
theorem coordinates (x : data) (p : M × I) : direction M I x p.2 p.1 = vector x p := by
  have e : ‖pack M I x‖ = √(total x) := by
    rw [PiLp.norm_eq_of_L2]
    simp only [PiLp.norm_sq_eq_of_L2]
    rfl
  change ‖pack M I x‖⁻¹ • x p.2 p.1 = _
  rw [e,Complex.real_smul,Complex.ofReal_inv]
  rfl

open Shannon Composite Universal

/-- Entropy of the smaller reduced state, in the original tensor coordinates. -/
def subsystem (z : Space M I) :=
  let v := fun p : M × I => z p.2 p.1
  vonNeumann 1 (ptraceB (ketbra v v))
omit [Nonempty M] [Nonempty I] [DecidableEq I] in
theorem subsystem_measurable : Measurable (subsystem M I) := by
  let f := fun z : Space M I => fun i j => z i j
  have mf : Measurable f := by unfold f; fun_prop
  have ht : Measurable (total (I := I) (M := M)) := by unfold total weight; fun_prop
  have eq : subsystem M I = fun z => total (f z) * entropy (f z) + negMulLog (total (f z)) := by
    funext z
    rw [scale,sub_add_cancel]
    dsimp only [subsystem]
    apply congrArg (vonNeumann 1)
    ext a b
    simp [gram,ptraceB_apply,Matrix.sum_apply,ketbra_apply,f]
  rw [eq]
  exact ((ht.comp mf).mul (measurable_entropy.comp mf)).add
    (continuous_negMulLog.measurable.comp (ht.comp mf))
omit [Nonempty M] [Nonempty I] [DecidableEq I] in
theorem variance_identity : Var[subsystem M I; haar M I] = Var[entropy; samples M I] := by
  unfold haar
  rw [variance_map (subsystem_measurable M I).aemeasurable
    (direction_measurable M I).aemeasurable]
  have h : subsystem M I ∘ direction M I = entropy := by
    funext x
    simp only [Function.comp_apply,subsystem,value,
      show (fun p : M × I => direction M I x p.2 p.1) = vector x from funext (coordinates M I x)]
  rw [h]

end
end Theory.HaarEntropy
