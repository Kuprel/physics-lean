import FromAxioms.TranslationSpectrum

/-!
# Momentum projections on the original Hilbert space

Split a cyclic spectral realization by indicator functions. A state
missing a set and its complement is zero, so the split is independent
of the realization. This also gives linearity and covariance.
-/

namespace FromAxioms.MomentumProjection
open MeasureTheory Filter TranslationSpectrum SpectralCharacters
open scoped ENNReal
noncomputable section

variable {X H : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section
variable {μ : Measure X} [IsFiniteMeasure μ] {s : Set X}

def cut (μ : Measure X) [IsFiniteMeasure μ] (hs : MeasurableSet s) : Lp ℂ 2 μ :=
  indicatorConstLp 2 hs (measure_ne_top _ _) (1:ℂ)

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem cut_ae (hs : MeasurableSet s) :
    ⇑(cut μ hs) =ᵐ[μ] s.indicator (fun _ => (1:ℂ)) := indicatorConstLp_coeFn

omit [BorelSpace X] [SecondCountableTopology X] [CompleteSpace X]
  [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem cut_distribution (hs : MeasurableSet s) :
    distribution (cut μ hs) = μ.restrict s := by
  rw [distribution,← withDensity_indicator_one hs]
  apply withDensity_congr_ae
  filter_upwards [cut_ae (μ := μ) hs] with p hp
  by_cases m : p ∈ s <;> simp [weight,hp,m]

omit [SecondCountableTopology X] [CompleteSpace X] in
theorem split (hs : MeasurableSet s) : cut μ hs + cut μ hs.compl = vec μ 0 := by
  apply Lp.ext
  filter_upwards [cut_ae (μ := μ) hs,cut_ae (μ := μ) hs.compl,
    Lp.coeFn_add (cut μ hs) (cut μ hs.compl),vec_ae (μ := μ) 0] with p u v w r
  rw [w, Pi.add_apply,u,v,r]
  by_cases m : p ∈ s <;> simp [m,e]

end

variable (D : Data X H) {s t : Set X}

theorem exists_part (hs : MeasurableSet s) (x : H) :
    ∃ y, D.μ y = (D.μ x).restrict s ∧ D.μ (x-y) = (D.μ x).restrict sᶜ := by
  obtain ⟨F,hF,_,d⟩ := D.cyclic x
  have h : F (cut (D.μ x) hs) + F (cut (D.μ x) hs.compl) = x := by
    rw [← map_add,split,hF,D.zero]
  refine ⟨F (cut (D.μ x) hs), (d _).trans (cut_distribution hs), ?_⟩
  rw [show x - F (cut (D.μ x) hs) = F (cut (D.μ x) hs.compl) by
    rw [sub_eq_iff_eq_add, add_comm,h],d,cut_distribution]

def part (hs : MeasurableSet s) (x : H) := (exists_part D hs x).choose

theorem law (hs : MeasurableSet s) (x : H) :
    D.μ (part D hs x) = (D.μ x).restrict s := (exists_part D hs x).choose_spec.1

theorem inside (hs : MeasurableSet s) (x : H) : part D hs x ∈ D.nullSpace sᶜ := by
  apply (D.null_iff _ _).mpr
  rw [law,Measure.restrict_apply hs.compl,Set.compl_inter_self,measure_empty]

theorem outside (hs : MeasurableSet s) (x : H) : x - part D hs x ∈ D.nullSpace s := by
  apply (D.null_iff _ _).mpr
  rw [show D.μ (x - part D hs x) = _ from (exists_part D hs x).choose_spec.2,
    Measure.restrict_apply hs,Set.inter_compl_self,measure_empty]

theorem unique (hs : MeasurableSet s) {x y : H} (a : y ∈ D.nullSpace sᶜ)
    (b : x - y ∈ D.nullSpace s) : part D hs x = y := by
  let z := part D hs x - y
  have u : z ∈ D.nullSpace sᶜ := (D.nullSpace _).sub_mem (inside D hs x) a
  have v : z ∈ D.nullSpace s := by
    rw [show z = (x - y) - (x - part D hs x) by unfold z; abel]
    exact (D.nullSpace _).sub_mem b (outside D hs x)
  have w : D.μ z Set.univ = 0 := by
    rw [← measure_add_measure_compl hs,(D.null_iff z s).mp v,
      (D.null_iff z sᶜ).mp u,add_zero]
  have h := D.mass z
  rw [Measure.real_def,w,ENNReal.toReal_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h.symm))

def linear (hs : MeasurableSet s) : Module.End ℂ H where
  toFun := part D hs
  map_add' x y := by
    apply unique D hs ((D.nullSpace _).add_mem (inside D hs x) (inside D hs y))
    rw [add_sub_add_comm]
    exact (D.nullSpace _).add_mem (outside D hs x) (outside D hs y)
  map_smul' c x := by
    apply unique D hs ((D.nullSpace _).smul_mem c (inside D hs x))
    rw [← smul_sub]
    exact (D.nullSpace _).smul_mem c (outside D hs x)

theorem probability (hs : MeasurableSet s) (x : H) : ‖part D hs x‖^2 = (D.μ x).real s := by
  rw [← D.mass,law,Measure.real_def,Measure.restrict_apply_univ]
  rfl

def P (hs : MeasurableSet s) : H →L[ℂ] H :=
  (linear D hs).mkContinuous 1 fun x => by
    rw [one_mul]
    change ‖part D hs x‖ ≤ ‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [probability,← D.mass]
    exact measureReal_mono (Set.subset_univ s)

theorem intersection (hs : MeasurableSet s) (ht : MeasurableSet t) (x : H) :
    P D hs (P D ht x) = P D (hs.inter ht) x := by
  symm
  apply unique D (hs.inter ht)
  · apply (D.null_iff _ _).mpr
    change D.μ (part D hs (part D ht x)) _ = 0
    rw [law,law,Measure.restrict_restrict hs,Measure.restrict_apply (hs.inter ht).compl,
      Set.compl_inter_self,measure_empty]
  · have u : x - part D ht x ∈ D.nullSpace (s ∩ t) :=
      (D.null_iff _ _).mpr (measure_mono_null Set.inter_subset_right
        ((D.null_iff _ _).mp (outside D ht x)))
    have v : part D ht x - part D hs (part D ht x) ∈ D.nullSpace (s ∩ t) :=
      (D.null_iff _ _).mpr (measure_mono_null Set.inter_subset_left
        ((D.null_iff _ _).mp (outside D hs (part D ht x))))
    have w := (D.nullSpace _).add_mem u v
    rw [sub_add_sub_cancel] at w
    exact w

theorem sq_norm (hs : MeasurableSet s) (x : H) : ‖P D hs x‖^2 = (D.μ x).real s :=
  probability D hs x

theorem projection (hs : MeasurableSet s) (x : H) : P D hs (P D hs x) = P D hs x := by
  exact unique D hs (inside D hs x) (by rw [sub_self]; exact (D.nullSpace s).zero_mem)

theorem pythagoras (hs : MeasurableSet s) (x : H) :
    ‖P D hs x‖^2 + ‖x - P D hs x‖^2 = ‖x‖^2 := by
  have m : D.μ (x - P D hs x) = (D.μ x).restrict sᶜ := (exists_part D hs x).choose_spec.2
  rw [sq_norm, ← D.mass (x - P D hs x), m, ← D.mass x, ← measureReal_add_measureReal_compl (μ := D.μ x) hs]
  simp [Measure.real_def]

/-- Reflect the component on the complementary set. -/
def reflect (hs : MeasurableSet s) : H →ₗᵢ[ℂ] H where
  toLinearMap := (P D hs).toLinearMap + (P D hs).toLinearMap - LinearMap.id
  norm_map' x := by
    change ‖P D hs x + P D hs x - x‖ = ‖x‖
    let y := P D hs x + P D hs x - x
    have eq : P D hs y = P D hs x := by
      rw [show y = _ from rfl,map_sub,map_add,projection,add_sub_cancel_right]
    have b := pythagoras D hs y
    rw [eq,show y - P D hs x = -(x - P D hs x) by unfold y; abel, norm_neg, pythagoras] at b
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp b.symm

theorem self_adjoint (hs : MeasurableSet s) : IsSelfAdjoint (P D hs) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  have h : reflect D hs (reflect D hs y) = y := by
    change P D hs (P D hs y + P D hs y - y) + P D hs (P D hs y + P D hs y - y) -
      (P D hs y + P D hs y - y) = y
    rw [map_sub,map_add,projection]
    abel
  have b := (reflect D hs).inner_map_map x (reflect D hs y)
  rw [h] at b
  change inner ℂ (P D hs x + P D hs x - x) y = inner ℂ x (P D hs y + P D hs y - y) at b
  rw [inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,sub_left_inj,
    ← two_mul,← two_mul] at b
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) b

theorem transport (V : H ≃ₗᵢ[ℂ] H) {g : X → X} (mg : Measurable g)
    (cov : ∀ y, D.μ (V y) = (D.μ y).map g) (hs : MeasurableSet s) (x : H) :
    P D hs (V x) = V (P D (mg hs) x) := by
  apply unique D hs
  · apply (D.null_iff _ _).mpr
    rw [cov,Measure.map_apply mg hs.compl]
    exact (D.null_iff _ _).mp (inside D (mg hs) x)
  · apply (D.null_iff _ _).mpr
    rw [← map_sub,cov,Measure.map_apply mg hs]
    exact (D.null_iff _ _).mp (outside D (mg hs) x)

theorem sub (hs : MeasurableSet s) (ht : MeasurableSet t) (st : s ⊆ t) (x : H) :
    P D hs (P D ht x) = P D hs x := by
  have a := intersection D hs ht x
  have b : s ∩ t = s := Set.inter_eq_self_of_subset_left st
  exact a.trans (congrArg (fun u : {u : Set X // MeasurableSet u} => P D u.2 x)
    (Subtype.ext b : (⟨s ∩ t,hs.inter ht⟩ : {u : Set X // MeasurableSet u}) = ⟨s,hs⟩))

theorem disjoint (hs : MeasurableSet s) (ht : MeasurableSet t) (st : Disjoint s t) (x : H) :
    P D hs (P D ht x) = 0 := by
  rw [intersection]
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [sq_norm,Set.disjoint_iff_inter_eq_empty.mp st,measureReal_empty]

/-- Countable additivity in the strong operator topology. -/
theorem countable {ι : Type*} [Countable ι] {A : ι → Set X}
    (hs : ∀ i, MeasurableSet (A i)) (d : Pairwise (Function.onFun Disjoint A)) (x : H) :
    HasSum (fun i => P D (hs i) x) (P D (MeasurableSet.iUnion hs) x) := by
  classical
  let y := P D (MeasurableSet.iUnion hs) x
  let v := fun i => P D (hs i) x
  let m := D.μ x
  have e (F : Finset ι) :
      ‖y - ∑ i ∈ F, v i‖^2 = m.real (⋃ i, A i) - ∑ i ∈ F, m.real (A i) := by
    induction F using Finset.induction_on with
    | empty => simp [y,m,sq_norm]
    | @insert j F hj ih =>
      have z : P D (hs j) (y - ∑ i ∈ F, v i) = v j := by
        rw [map_sub,map_sum,show P D (hs j) y = v j from
          sub D _ _ (Set.subset_iUnion A j) x,Finset.sum_eq_zero,sub_zero]
        intro i hi
        exact disjoint D _ _ (d (show j ≠ i by rintro rfl; contradiction)) x
      have eq := pythagoras D (hs j) (y - ∑ i ∈ F, v i)
      rw [z, ih,show ‖v j‖^2 = m.real (A j) from sq_norm D _ _] at eq
      rw [Finset.sum_insert hj,Finset.sum_insert hj,add_comm (v j),← sub_sub]
      linarith
  have sum : HasSum (fun i => m.real (A i)) (m.real (⋃ i, A i)) := by
    have a : ∑' i, m (A i) ≠ ∞ := by rw [← measure_iUnion d hs]; finiteness
    rw [Measure.real_def,measure_iUnion d hs,ENNReal.tsum_toReal_eq (fun i => measure_ne_top _ _)]
    exact ENNReal.hasSum_toReal a
  apply tendsto_iff_dist_tendsto_zero.mpr
  have limit := (tendsto_const_nhds (x := m.real (⋃ i, A i)) |>.sub sum).sqrt
  simp only [sub_self,Real.sqrt_zero] at limit
  refine limit.congr' (Eventually.of_forall fun F => ?_)
  rw [← e,Real.sqrt_sq (norm_nonneg _)]
  exact (dist_eq_norm_sub' _ _).symm

theorem univ (x : H) : P D MeasurableSet.univ x = x := by
  apply unique D MeasurableSet.univ
  · apply (D.null_iff _ _).mpr
    simp
  · rw [sub_self]
    exact (D.nullSpace _).zero_mem

end
end FromAxioms.MomentumProjection
