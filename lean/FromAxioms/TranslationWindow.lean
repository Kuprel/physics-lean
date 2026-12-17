import FromAxioms.PatchBoundary
import FromAxioms.SpectralPhases
import FromAxioms.StoneConverse

/-!
# Negative windows for the Cayley model of a translation group

The inverse Cayley coordinate need not be continuous at the pole.
Test it on windows of the form r f using the continuous multiplier for
the unitary action on the range of r.
-/
namespace FromAxioms.PositiveTranslation
noncomputable section
open MeasureTheory Filter Topology Complex Stone StoneSpectral StoneMultiplier
  CutEntropy ModularStrip WedgeWave NullWedge
open scoped InnerProductSpace ComplexConjugate
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : Model X H)

def momentum (z : X) := -(M.b z / M.r z).re

omit [T2Space X] in
theorem measurable_p : Measurable (momentum M) :=
  (Complex.continuous_re.measurable.comp
    (M.b.continuous.measurable.div M.r.continuous.measurable)).neg

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem mode_at (t : ℝ) (z : X) :
    mode M.r M.b t z = M.r z * osc (momentum M z) t := by
  unfold mode value momentum osc
  simp only [ContinuousMap.coe_mk,ofReal_neg,mul_neg,neg_mul]

omit [T2Space X] [MeasurableSpace X] [BorelSpace X] in
theorem move (t : ℝ) (f : C(X,ℂ)) (x : H) :
    (flow M).U t (M.calcOp (M.r*f) x) = M.calcOp (mode M.r M.b t*f) x := by
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
  exact on_range M t _

theorem window (t : ℝ) (f : C(X,ℂ)) (x : H) :
    amp ((flow M).U t) (M.calcOp (M.r*f) x) =
      ∫ z, (↑(‖(M.r*f) z‖^2):ℂ) * osc (momentum M z) t ∂VectorMeasure.law M.calcOp x := by
  rw [amp,move,← ContinuousLinearMap.adjoint_inner_right,
    ← ContinuousLinearMap.star_eq_adjoint,← mul_apply_eq_comp,← map_star,← map_mul,
    ← VectorMeasure.integral]
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [ContinuousMap.mul_apply,ContinuousMap.star_apply,star_def,
    ← normSq_eq_norm_sq,← mul_conj,ContinuousMap.mul_apply,ContinuousMap.mul_apply,mode_at]
  ring

theorem kill_window (b : ∀ x, Both (flow M).U x x)
    {L ε : ℝ} (hL : 0 ≤ L) (he : 0 < ε) (f : C(X,ℂ))
    (s : ∀ z, f z ≠ 0 → 0 ≤ momentum M z + L ∧ momentum M z ≤ -ε) :
    M.calcOp (M.r*f) = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  let y := M.calcOp (M.r*f) x
  let w := fun z => ‖(M.r*f) z‖^2
  let μ := VectorMeasure.law M.calcOp x
  let p := fun z => (momentum M z,w z)
  have cw : Continuous w := (M.r*f).continuous.norm.pow 2
  have mp : Measurable p := (measurable_p M).prodMk cw.measurable
  have i : Integrable w μ := cw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have mass : (∫ u, u.2 ∂μ.map p) = ‖y‖^2 := by
    rw [integral_map mp.aemeasurable measurable_snd.aestronglyMeasurable]
    exact (SpectralPhases.square M.calcOp x (M.r*f)).symm
  suffices ‖y‖^2 ≤ 0 by
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])
  refine no_band hL he ((integrable_map_measure measurable_snd.aestronglyMeasurable
    mp.aemeasurable).mpr i) ?_ mass (b y) ?_ ?_ ?_
  · apply (ae_map_iff mp.aemeasurable (by measurability)).mpr
    refine ae_of_all _ fun z => ⟨sq_nonneg _,?_⟩
    by_cases hz : f z = 0
    · left; simp [p,w,hz]
    right;exact s _ hz
  · intro t
    simpa only [LinearIsometryEquiv.norm_map,sq] using
      norm_inner_le_norm (𝕜:=ℂ) y ((flow M).U (radius t) y)
  · intro t
    simpa only [LinearIsometryEquiv.norm_map,sq] using
      norm_inner_le_norm (𝕜:=ℂ) ((flow M).U (radius t) y) y
  intro t
  rw [integral_map mp.aemeasurable (by unfold osc;fun_prop),twist_edge]
  exact window M (radius t) f x

theorem positive (faith : Function.Injective M.calcOp) (b : ∀ x, Both (flow M).U x x) (z : X) :
    0 ≤ momentum M z := by
  by_contra! bad
  let L := 1 - momentum M z
  let ε := -momentum M z / 2
  have hL : 0 ≤ L := by unfold L;linarith
  have he : 0 < ε := by unfold ε;linarith
  have hr : M.r z ≠ 0 := by
    intro h
    simp [momentum,h] at bad
  have c : ContinuousAt (momentum M) z :=
    (continuous_re.continuousAt.comp
      (M.b.continuous.continuousAt.div M.r.continuous.continuousAt hr)).neg
  have h : {u | 0 < momentum M u + L ∧ momentum M u < -ε} ∈ 𝓝 z :=
    ((c.add_const L).eventually (lt_mem_nhds (by unfold L;linarith))).and
      (c.eventually (gt_mem_nhds (by unfold ε;linarith)))
  let S := {u | 0 < momentum M u + L ∧ momentum M u < -ε}
  have dis : Disjoint ({z} : Set X) (interior S)ᶜ :=
    Set.disjoint_singleton_left.mpr (not_not.mpr (mem_interior_iff_mem_nhds.mpr h))
  obtain ⟨f,hf,hz,_,_⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton
    isOpen_interior.isClosed_compl dis
  let g : C(X,ℂ) := ⟨fun u => ↑(f u),continuous_ofReal.comp f.continuous⟩
  have hg : M.calcOp (M.r*g) = 0 := by
    apply kill_window M b hL he
    intro u hu
    have a : u ∈ interior {v | 0 < momentum M v + L ∧ momentum M v < -ε} := by
      by_contra hn
      exact hu (by simp [g,show f u = 0 from hz hn])
    have r := interior_subset a
    exact ⟨r.1.le,r.2.le⟩
  have e := DFunLike.congr_fun (faith (hg.trans (map_zero M.calcOp).symm)) z
  simp [g,show f z = 1 from hf (Set.mem_singleton _),hr] at e

end
end FromAxioms.PositiveTranslation
