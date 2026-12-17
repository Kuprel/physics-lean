import FromAxioms.TimeOrdering
import FromAxioms.TimeFullBound

/-!
# The same continuation recovers unrestricted Euclidean products

For each tuple of distinct times, sort the slots and move the first
time strictly above zero by a common translation. Evaluate the single
holomorphic moment there. The diagonals have measure zero. A uniform
moment estimate and rapid decrease allow overlapping supports and
arbitrary Schwartz tails.
-/
namespace FromAxioms.TimeAllEuclidean
open Function MeasureTheory Filter Topology Finset Complex
open SectionDecay (Times Tests Profiles q budget tail)
open TimeGaps (Points)
open FiniteTube (axis)
open SharpAnalytic (M tube)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open TimeDisintegration (value)
open BulkDistribution (Φ)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht)

def ordered (s : Times k) : Times k := fun i => s (Tuple.sort s i) + (‖s‖+1)

theorem member {s : Times k} (h : Injective s) : axis (ordered s) ∈ tube k := by
  apply TimeEuclidean.axis_mem
  · intro i
    have d := norm_le_pi_norm s (Tuple.sort s i)
    rw [Real.norm_eq_abs] at d
    unfold ordered
    linarith [(abs_le.mp d).1]
  have m := (Tuple.monotone_sort s).strictMono_of_injective (h.comp (Tuple.sort s).injective)
  intro i j a
  unfold ordered
  rw [add_lt_add_iff_right]
  exact m a

/-- Values on coincident times do not enter the integral. -/
def evaluate (W : Points k → Profiles k → ℂ) (F : Tests k) (s : Times k) :=
  W (axis (ordered s)) (q s F ∘ Tuple.sort s)

theorem read {s : Times k} (h : Injective s) (F : Tests k) :
    evaluate (M A) F s = value ht F 1 s := by
  let σ := Tuple.sort s
  let g := fun i => (q s F i).val
  rw [evaluate,SharpEuclidean.identify A (member h),value,one_mul]
  have e := SliceMotion.invariant ht univ (s ∘ σ) (g ∘ σ) (‖s‖+1)
  have d := Equiv.prod_comp σ (TimeDisintegration.row ht F s)
  exact congrArg ofReal (e.trans (congrArg (BulkState.state ht) d))

theorem agree (F : Tests k) :
    evaluate (M A) F =ᵐ[volume] value ht F 1 := by
  filter_upwards [TimeOrdering.generic k] with s hs using read A hs.2 F

include A in
theorem vary {s : Times k} (h : Injective s) :
    Continuous (fun F : Tests k => value ht F 1 s) := by
  have e : Continuous (fun F : Tests k => q s F) :=
    SectionDecay.joint.comp (f := fun F => (s,F)) (continuous_const.prodMk continuous_id)
  have d : Continuous (fun F : Tests k => q s F ∘ Tuple.sort s) :=
    continuous_pi fun i => (continuous_apply (Tuple.sort s i)).comp e
  simp_rw [← read A h,evaluate,← SharpAnalytic.form_apply A (member h)]
  exact (map_continuous (SharpAnalytic.form A (member h))).comp d

include A in
theorem limit {G : ℕ → Tests k} {F : Tests k} (p : Tendsto G atTop (𝓝 F)) :
    Tendsto (fun n => ∫ s, value ht (G n) 1 s) atTop (𝓝 (∫ s, value ht F 1 s)) := by
  obtain ⟨C,a,m⟩ := TimeFullBound.major ht k
  let B := C * (budget (k+1) F + 1)
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun n s => value ht (G n) 1 s) (f := value ht F 1) (fun s => tail s * B)
    (Eventually.of_forall fun n => (TimeFullBound.integrable ht (G n)).aestronglyMeasurable)
    ?_ (SectionDecay.integrable.mul_const B) ?_
  · have e := ((SectionDecay.continuous_budget (k+1)).tendsto F).comp p
    filter_upwards [e.eventually_lt_const (lt_add_one _)] with n hn
    exact ae_of_all _ fun s => (m _ s).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn.le a) (SectionDecay.tail_nonneg s))
  filter_upwards [TimeOrdering.generic k] with s hs
  exact ((vary A hs.2).tendsto F).comp p

theorem integral (F : Tests k) :
    Integrable (evaluate (M A) F) volume ∧
    (∫ s, evaluate (M A) F s) = ↑(BulkState.state ht (∏ i, Φ ht (F i))) := by
  refine ⟨(TimeFullBound.integrable ht F).congr (agree A F).symm,?_⟩
  rw [integral_congr_ae (agree A F)]
  let G : ℕ → Tests k := fun n i => PlaneFocus.truncate (F i) n
  have p : Tendsto G atTop (𝓝 F) := tendsto_pi_nhds.mpr fun i => PlaneFocus.tendsto (F i)
  have a := (continuous_ofReal.comp (BulkDistribution.joint ht k)).tendsto F
  refine tendsto_nhds_unique_of_eventuallyEq (limit A p) (a.comp p) (Eventually.of_forall fun n => ?_)
  have b := TimeDisintegration.equality ht (F := G n)
    (fun i => SliceIntegral.compact (PlaneFocus.compact (F i) n)) 1
  rw [one_mul] at b
  exact b

theorem lattice (hs : 2*t ≤ UniformClustering.radius) (F : Tests k) :
    Tendsto (fun n => (SchwingerGrowth.sample t n (SchwingerGrowth.tensor (fun i => F i)) : ℂ))
      atTop (𝓝 (∫ s, evaluate (M A) F s)) := by
  rw [(integral A F).2]
  exact (continuous_ofReal.tendsto _).comp (SchwingerBlocks.pure ht hs F)

theorem growing (hs : 2*t ≤ UniformClustering.radius) (F : Tests k)
    {w : ∀ n, QuarticLattice.Site n → ℝ} (hw : ∀ n, WindowGeometry.Region (w n))
    (e : BulkRotation.Exhaust w) (R : GreenLimit.Rotation) :
    Tendsto (fun n => (RegionProducts.moment (hw n) t Finset.univ
      (fun i => FreeKernel.pull R (F i)) : ℂ)) atTop
      (𝓝 (∫ s, evaluate (M A) F s)) := by
  rw [(integral A F).2]
  exact (continuous_ofReal.tendsto _).comp (BulkRotation.growing ht hs hw e Finset.univ F R)

end
end FromAxioms.TimeAllEuclidean
