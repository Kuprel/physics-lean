import FromAxioms.TranslationWindow
import FromAxioms.GraphPowers
import FromAxioms.PairedTranslation

/-!
# Positive translation laws for the patch representation

Remove the resolvent from the continuous Cayley modes by bounded
cutoffs. This gives the translation distribution for every vector,
without a generator-domain hypothesis.
-/
namespace FromAxioms.PositiveTranslation
noncomputable section
open MeasureTheory Filter Topology Complex Stone StoneSpectral StoneMultiplier
  CutEntropy ModularStrip WedgeWave NullWedge
open scoped InnerProductSpace ComplexConjugate
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Model X H)

def truncate (d : ℝ) (hd : 0 < d) : C(X,ℂ) :=
  ⟨fun z => conj (M.r z) / ↑(‖M.r z‖^2+d), by
    have p (z : X) : 0 < ‖M.r z‖^2+d := by positivity
    exact (continuous_conj.comp M.r.continuous).div
      (continuous_ofReal.comp ((M.r.continuous.norm.pow 2).add continuous_const))
      fun z => Complex.ofReal_ne_zero.mpr (p z).ne'⟩

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem trunc_eq {d : ℝ} (hd : 0 < d) (z : X) :
    (M.r * truncate M d hd) z = (↑(‖M.r z‖^2/(‖M.r z‖^2+d)):ℂ) := by
  rw [ContinuousMap.mul_apply,ofReal_div]
  change M.r z * (conj (M.r z) / _) = _
  rw [← mul_div_assoc,mul_conj,normSq_eq_norm_sq]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem trunc_le {d : ℝ} (hd : 0 < d) (z : X) : ‖(M.r * truncate M d hd) z‖ ≤ 1 := by
  rw [trunc_eq,norm_real,Real.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  linarith

theorem characteristic (x : H) (t : ℝ) :
    amp ((flow M).U t) x =
      ∫ z, SpectralPhases.wave (momentum M z) t ∂VectorMeasure.law M.calcOp x := by
  obtain ⟨d,_,pos,lim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  let f := fun n => truncate M (d n) (pos n)
  let g := fun n => M.r * f n
  let μ := VectorMeasure.law M.calcOp x
  have l : ∀ᵐ z ∂μ, Tendsto (fun n => g n z) atTop (𝓝 1) := by
    filter_upwards [VectorMeasure.ae_ne_zero M.calcOp x M.r M.dense] with z hz
    have a := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
    have e := (tendsto_const_nhds (x:=‖M.r z‖^2)).div
      (lim.const_add (‖M.r z‖^2)) (by simpa using a)
    simp only [add_zero,div_self a] at e
    simp only [g,f,trunc_eq]
    simpa only [ofReal_one] using! (continuous_ofReal.continuousAt.tendsto.comp e)
  have k : Tendsto (fun n => M.calcOp (g n) x) atTop (𝓝 x) := by
    have h : Tendsto (fun n => ∫ z, ‖(g n - 1) z‖^2 ∂μ)
        atTop (𝓝 (∫ _ : X, (0:ℝ) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2^2)
        (.of_forall fun n => ((g n - 1).continuous.norm.pow 2).aestronglyMeasurable)
        (.of_forall fun n => ae_of_all _ fun z => ?_) (integrable_const _) ?_
      · rw [Real.norm_of_nonneg (sq_nonneg _),ContinuousMap.sub_apply,ContinuousMap.one_apply]
        apply pow_le_pow_left₀ (norm_nonneg _)
        exact (norm_sub_le _ _).trans ((add_le_add (trunc_le M (pos n) z)
          (norm_one (α:=ℂ)).le).trans_eq (by norm_num))
      filter_upwards [l] with z hz
      simpa using! ((hz.sub_const 1).norm.pow 2)
    unfold μ at h
    simp only [integral_zero,← SpectralPhases.square,map_sub,sub_apply,map_one,
      one_apply_eq_self,← dist_eq_norm] at h
    exact tendsto_iff_dist_tendsto_zero.mpr (by
      simpa only [Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using h.sqrt)
  have eq (n : ℕ) : ⟪x,(flow M).U t (M.calcOp (g n) x)⟫_ℂ =
      ∫ z, g n z * SpectralPhases.wave (momentum M z) t ∂μ := by
    unfold g
    rw [move,← VectorMeasure.integral]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    dsimp only
    rw [ContinuousMap.mul_apply,ContinuousMap.mul_apply,mode_at,osc,SpectralPhases.wave,
      ofReal_mul]
    ring_nf
  have h := (tendsto_const_nhds (x:=x)).inner (𝕜:=ℂ)
    (((flow M).U t).continuous.continuousAt.tendsto.comp k)
  simp only [Function.comp_def,eq] at h
  refine tendsto_nhds_unique h (tendsto_integral_filter_of_dominated_convergence
    (fun _ => 1) (.of_forall fun n => ?_) (.of_forall fun n => ae_of_all _ fun z => ?_)
    (integrable_const _) ?_)
  · exact ((g n).continuous.measurable.mul
      ((show Continuous (fun u => SpectralPhases.wave u t) by
        unfold SpectralPhases.wave;fun_prop).measurable.comp (measurable_p M))).aestronglyMeasurable
  · rw [norm_mul,SpectralPhases.modulus,mul_one]
    exact trunc_le M (pos n) z
  filter_upwards [l] with z hz
  simpa only [one_mul] using! hz.mul_const (SpectralPhases.wave (momentum M z) t)

def spectral (faith : Function.Injective M.calcOp) (b : ∀ x, Both (flow M).U x x)
    (x : H) : TranslationLaw (flow M).U x := by
  let ν := (VectorMeasure.law M.calcOp x).map (momentum M)
  have h (t : ℝ) : amp ((flow M).U t) x = ∫ p, SpectralPhases.wave p t ∂ν := by
    have c : Continuous (fun p => SpectralPhases.wave p t) := by
      unfold SpectralPhases.wave;fun_prop
    rw [characteristic,integral_map (measurable_p M).aemeasurable c.aestronglyMeasurable]
  refine ⟨ν,inferInstance,?_,fun t => (RelativeGraph.ModularSpectrum.parts (h t)).1,
    fun t => (RelativeGraph.ModularSpectrum.parts (h t)).2⟩
  exact (ae_map_iff (measurable_p M).aemeasurable measurableSet_Ici).mpr
    (ae_of_all _ (positive M faith b))

def law (F : Flow H) (b : ∀ x, Both F.U x x) (x : H) : TranslationLaw F.U x := by
  let h := Stone.self_adjoint F
  have e : flow (StoneConverse.model h) = F :=
    StoneConverse.flow_unique _ _ (StoneConverse.generates h)
  have k : ∀ y, Both (flow (StoneConverse.model h)).U y y := by rw [e];exact b
  have l := spectral (StoneConverse.model h)
    (cfcHom_injective (R:=ℂ) (StoneConverse.normal h)) k x
  rw [e] at l
  exact l

end
end FromAxioms.PositiveTranslation
