import math.SchwingerTube
import math.ParameterTube

/-!
# Uniform control down to the distributional boundary

The regularized pairing is continuous when both the depth and the
Schwartz test vary, including at depth zero.
-/
namespace Theory.SchwingerDepth
open Filter Topology Set MeasureTheory
open FiniteIdentity (Distribution)
open FiniteEdge (Test slice point dir)
open SchwartzEdge (pairing testDerivative)
open SchwingerUniqueness (Regular Trace)
noncomputable section
variable {ι : Type} [Fintype ι] {W : (ι → ℂ) → ℂ} {L : Distribution ι}

def value (W : (ι → ℂ) → ℂ) (L : Distribution ι) (p : Test ι) (y : ℝ) :=
  if y = 0 then L p else pairing (slice W) p y

theorem fixed (h : Regular W) (l : Trace W L) (p : Test ι) :
    Continuous (fun y : unitInterval => value W L p y) := by
  refine (continuousOn_iff_continuous_domRestrict (f := value W L p) (s := Icc 0 1)).mp ?_
  intro y hy
  rcases hy.1.eq_or_lt with e|e
  · subst y
    rw [continuousWithinAt_Icc_iff_Ici zero_lt_one,← insert_Ioi,continuousWithinAt_insert_self]
    unfold ContinuousWithinAt
    rw [show value W L p 0 = L p by simp [value]]
    apply (l p).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (ite_eq_right (show x ≠ 0 from (show 0 < x from hx).ne')).symm
  obtain ⟨d,B,b,g⟩ := h.growth
  have q := (SchwartzEdge.derivative (FiniteEdge.family h.analytic b g) p y e hy.2).continuousAt
  apply ContinuousAt.continuousWithinAt
  refine q.congr ?_
  filter_upwards [lt_mem_nhds e] with x hx
  simp only [value,ite_eq_right (show x ≠ 0 from hx.ne')]

theorem estimate (h : Regular W) (l : Trace W L) :
    ∃ A : Test ι → ℝ, Continuous A ∧ A 0 = 0 ∧
      ∀ (p : Test ι) (y : unitInterval), ‖value W L p y‖ ≤ A p := by
  obtain ⟨d,B,b,g⟩ := h.growth
  have f := FiniteEdge.family h.analytic b g
  let D := testDerivative (dir : ι → ℝ)
  obtain ⟨A,c,r,u⟩ := SchwingerTrace.uniform D.continuous (map_zero D) (SchwartzEdge.derivative f)
    (SchwartzEdge.control f)
  refine ⟨A,c,r,fun p y => ?_⟩
  unfold value
  split
  · refine le_of_tendsto (l p).norm ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx using (u p).2 _ hx.1 hx.2
  · exact (u p).2 _ (lt_of_le_of_ne y.property.1 (Ne.symm (by assumption))) y.property.2

theorem sub (h : Regular W) (L : Distribution ι) (p q : Test ι) (y : unitInterval) :
    value W L (p-q) y = value W L p y - value W L q y := by
  obtain ⟨d,B,b,g⟩ := h.growth
  have f := FiniteEdge.family h.analytic b g
  unfold value
  split
  · exact map_sub _ _ _
  · have e : 0 < (y:ℝ) := lt_of_le_of_ne y.property.1 (Ne.symm (by assumption))
    simp only [pairing,sub_apply,sub_mul]
    exact integral_sub (SchwartzEdge.integrable f p e y.property.2)
      (SchwartzEdge.integrable f q e y.property.2)

theorem jointly (h : Regular W) (l : Trace W L) :
    Continuous (fun q : Test ι × unitInterval => value W L q.1 q.2) := by
  obtain ⟨A,c,r,b⟩ := estimate h l
  refine continuous_iff_continuousAt.mpr fun q => ?_
  have v := ((fixed h l q.1).comp (continuous_snd (X := Test ι))).tendsto q
  have u : Tendsto (fun z : Test ι × unitInterval => A (z.1-q.1)) (𝓝 q) (𝓝 0) := by
    simpa only [Function.comp_def,Pi.sub_apply,sub_self,r] using
      (c.comp (continuous_fst.sub (continuous_const (y := q.1)))).tendsto (q : Test ι × unitInterval)

  have t : Tendsto (fun z : Test ι × unitInterval => value W L (z.1-q.1) z.2)
      (𝓝 q) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun z => b _ z.2) u)
  unfold ContinuousAt
  simpa only [Function.comp_apply,sub h,sub_add_cancel,zero_add] using t.add v

theorem scale (W : (ι → ℂ) → ℂ) (L : Distribution ι) (p : Test ι) (y c : ℝ) :
    value W L (c • p) y = c • value W L p y := by
  unfold value
  split
  · exact ContinuousLinearMap.map_smul_of_tower _ _ _
  · simp only [pairing,smul_apply,smul_mul_assoc,integral_smul]

open ParameterTube (Linear)

theorem linear {E : Type} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
    [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E] [FirstCountableTopology E]
    {F : E → (ι → ℂ) → ℂ} {T : E → Distribution ι} {M : E → FiniteIdentity.Moments ι}
    (u : ∀ x, Regular (F x)) (l : ∀ x, Trace (F x) (T x))
    (v : ∀ x s, (∀ i, 0 < s i) → F x (FiniteTube.axis s) = M x s)
    (b : ∀ s, (∀ i, 0 < s i) → Linear (fun x => M x s))
    (p : Test ι) (y : unitInterval) : Linear (fun x => value (F x) (T x) p y) := by
  have r (x : E) := SchwingerTube.representation (u x) (l x) (v x)
  by_cases q : (y:ℝ) = 0
  · simp only [value,ite_eq_left q]
    exact ParameterTube.boundary r b p
  have e : 0 < (y:ℝ) := lt_of_le_of_ne y.property.1 (Ne.symm q)
  simp only [value,ite_eq_right q,pairing]
  refine ParameterTube.integrate (G := fun x w => p w * slice (F x) y w) ?_ ?_ ?_
  · intro w
    refine ParameterTube.Linear.smul (p w) (ParameterTube.joint (fun x => (u x).analytic)
      ?_ (FiniteEdge.mem e w))
    intro s j
    simp_rw [fun x => v x s j]
    exact b s j
  · intro x
    exact p.continuous.mul ((u x).analytic.continuousOn.comp_continuous
      (FiniteEdge.embed.continuous.add continuous_const) (fun w => FiniteEdge.mem e w))
  · intro x
    obtain ⟨d,B,k,g⟩ := (u x).growth
    exact SchwartzEdge.integrable (FiniteEdge.family (u x).analytic k g) p e y.property.2

end
end Theory.SchwingerDepth
