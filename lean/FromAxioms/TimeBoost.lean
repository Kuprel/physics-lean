import FromAxioms.TimeVariation
import FromAxioms.TimeWords

/-!
# Lorentz covariance of the real-time distributions

At a fixed depth integration annihilates the total divergence.
The remaining correction has an explicit depth factor in every slot.
The tempered boundary therefore satisfies the boost identity, and
integration of the boost flow gives covariance at all rapidities.
-/
namespace FromAxioms.TimeBoost
open Function Filter Topology MeasureTheory Complex Finset
open BulkDistribution (Test)
open PlaneAction (boost)
open SliceSmooth (space)
open TimePlane (place)
open TimeSample (sample)
open TimeGaps (speed)
open TimeVariation (slot gen current correction)
open SectionDecay (Times Tests q)
open ScalarTransfer (Model)
open ScalarHamiltonian (vacuum)
open SmearFourth (Weak)
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

def form (k : ℕ) : PlaneWard.Form k ℂ :=
  ((innerSL ℂ (vacuum A)).restrictScalars ℝ).compContinuousMultilinearMap
    (TimeVectors.vector A k)

theorem read (F : Tests k) : form A k F = TimeWords.W A (List.ofFn F) := by
  rw [TimeWords.W,TimeWords.tensor]
  rfl

theorem at_depth (F : Tests k) {y : ℝ} (p : 0 < y) (u : y ≤ 2) :
    (∫ r, sample A (y • speed) F r) =
    ⟪vacuum A,TimeKernel.J (TimeVectors.kernel A k) F y⟫_ℂ := by
  rw [TimeKernel.J,← integral_inner (TimeKernel.integrable (TimeVectors.family A k) F p u)]
  congr 1
  funext r
  rw [TimeSample.sample,TimePlane.positions,SharpAnalytic.M,TimeVectors.value A _ p]
  rfl

theorem boundary (F : Tests k) :
    Tendsto (fun y : ℝ => ∫ r, sample A (y • speed) F r) (𝓝[>] 0) (𝓝 (form A k F)) := by
  have h := (tendsto_const_nhds (x := vacuum A) (f := 𝓝[>] (0:ℝ))).inner (𝕜 := ℂ)
    (TimeVectors.tendsto A F)
  refine h.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_two : (0:ℝ) < 2)] with y hy
  exact (at_depth A F hy.1 hy.2).symm

theorem corrected (F : Tests k) (i : Fin k) :
    Tendsto (fun y : ℝ => ∫ r, correction A (y • speed) i F r)
      (𝓝[>] 0) (𝓝 (form A k (slot i gen F))) := by
  have d : Tendsto (fun y : ℝ => I * (↑((y • speed) i):ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have e : Continuous (fun y : ℝ => I * (↑((y • speed) i):ℂ)) := by
      simp only [Pi.smul_apply,smul_eq_mul]
      fun_prop
    simpa using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have h := (boundary A (slot i gen F)).sub (d.mul (boundary A (slot i space F)))
  rw [zero_mul,sub_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have p := TimePlane.vertical (k := k) (show 0 < y from hy)
  unfold correction
  rw [integral_sub (TimeSample.decay A p _).integrable
    ((TimeSample.decay A p _).integrable.const_mul _),integral_const_mul]

theorem ward (h : 2*t ≤ UniformClustering.radius) (F : Tests k) :
    PlaneWard.variation boost (form A k) F = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (tendsto_finsetSum univ fun i _ => corrected A F i) tendsto_const_nhds ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  have p := TimePlane.vertical (k := k) (show 0 < y from hy)
  rw [← integral_finsetSum univ fun i _ => TimeVariation.integrable A p F i]
  simp_rw [← TimeVariation.divergence A h p]
  exact (current A p F).integral

theorem invariant (h : 2*t ≤ UniformClustering.radius) (F : Tests k) (a : ℝ) :
    form A k (PlaneWard.vary boost a F) = form A k F :=
  (PlaneWard.equivalence boost (form A k)).mpr (ward A h) F a

theorem words (h : 2*t ≤ UniformClustering.radius) (w : List Test) (a : ℝ) :
    TimeWords.W A (w.map (boost.pull a)) = TimeWords.W A w := by
  have e := invariant A h w.get a
  rw [read,read] at e
  change TimeWords.W A (List.ofFn ((boost.pull a) ∘ w.get)) = _ at e
  rw [← List.map_ofFn,List.ofFn_get] at e
  exact e

end
end FromAxioms.TimeBoost
