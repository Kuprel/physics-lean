import FromAxioms.SliceSections
import FromAxioms.PlaneMesh

/-!
# Integration of measurements on the time mesh

The state uses an ultrafilter. We first apply ordinary sequential
dominated convergence to the fixed continuous function. The remaining
error is controlled by the row of maximum weighted discrepancy. Its
time has a limit along the same ultrafilter by compactness.
-/
namespace FromAxioms.SliceMesh
open Filter Topology MeasureTheory Finset QuarticLattice
open BulkDistribution (coord weight wp)
open PlaneMesh (strip)
open SliceMoments (Times)
open MassiveGreen (spacing_pos)
open scoped Fin.CommRing
noncomputable section
variable {n : ℕ}

def stair (g : ℝ → ℝ) (n : ℕ) (x : ℝ) :=
  ∑ i : Axis n, (strip i).indicator (fun _ => g (coord i)) x

theorem unique {i : Axis n} {x : ℝ} (h : x ∈ strip i) : BulkTransport.round x n = i := by
  change ((⌊x*((n:ℝ)+1)⌋:ℤ) : Axis n) = i
  rw [(PlaneMesh.identify _ _).mp h,BulkTransport.cast]

theorem read (g : ℝ → ℝ) {i : Axis n} {x : ℝ} (h : x ∈ strip i) :
    stair g n x = g (coord i) := by
  rw [stair,sum_eq_single_of_mem i (mem_univ _),Set.indicator_of_mem h]
  intro j _ ne
  exact Set.indicator_of_notMem (fun p => ne ((unique p).symm.trans (unique h))) _

theorem step_int (g : ℝ → ℝ) (i : Axis n) :
    Integrable ((strip i).indicator (fun _ => g (coord i))) volume := by
  rw [integrable_indicator_iff (show MeasurableSet (strip i) from measurableSet_Ico)]
  exact integrableOn_const (by rw [strip,Real.volume_Ico]; exact ENNReal.ofReal_ne_top)

theorem integral (g : ℝ → ℝ) (n : ℕ) :
    (∫ x, stair g n x) = ∑ i : Axis n, spacing n * g (coord i) := by
  unfold stair
  rw [integral_finsetSum _ (fun i _ => step_int g i)]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (show MeasurableSet (strip i) from measurableSet_Ico),
    Measure.real, strip, Real.volume_Ico, add_sub_cancel_left,
    ENNReal.toReal_ofReal (spacing_pos n).le,smul_eq_mul]

variable {R : ℝ} {g : ℝ → ℝ}

theorem riemann (r : 0 ≤ R) (h : Continuous g) (k : ∀ x, R < |x| → g x = 0) :
    Tendsto (fun n => ∑ i : Axis n, spacing n * g (coord i)) atTop (𝓝 (∫ x, g x)) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn h.continuousOn
  have p : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨neg_nonpos.mpr r,r⟩)
  let D := Set.Icc (-R) (R+1)
  let H := D.indicator (fun _ => B)
  have m : MeasurableSet D := measurableSet_Icc
  have a : Integrable H volume :=
    (integrable_indicator_iff m).mpr (integrableOn_const (by
      unfold D; rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
  have q (x : ℝ) : 0 ≤ H x := Set.indicator_nonneg (fun _ _ => p) _
  have d (n : ℕ) (x : ℝ) : ‖stair g n x‖ ≤ H x := by
    by_cases b : ∃ i : Axis n, x ∈ strip i
    · obtain ⟨i,hi⟩ := b
      rw [read g hi]
      rcases le_or_gt |coord i| R with c|c
      · have l : x ∈ D := by
          have t : spacing n ≤ 1 := inv_le_one_of_one_le₀ (by simp)
          exact ⟨(abs_le.mp c).1.trans hi.1,hi.2.le.trans (add_le_add (abs_le.mp c).2 t)⟩
        rw [show H x = B from Set.indicator_of_mem l _]
        exact hB _ (abs_le.mp c)
      rw [k _ c, norm_zero]
      exact q x
    push Not at b
    rw [stair,sum_eq_zero (fun i _ => Set.indicator_of_notMem (b i) _),norm_zero]
    exact q x
  simp_rw [← integral]
  refine tendsto_integral_of_dominated_convergence H
    (fun n => (integrable_finsetSum _ (fun i _ => step_int g i)).aestronglyMeasurable)
    a (fun n => Eventually.of_forall (d n)) ?_
  refine Eventually.of_forall fun x => ?_
  have e : Tendsto (fun n => coord (BulkTransport.round x n)) atTop (𝓝 x) :=
    (continuous_fst.tendsto (x,(0:ℝ))).comp (PlaneMesh.precise (x,0))
  exact ((h.tendsto _).comp e).congr'
    ((PlaneMesh.covers x).mono fun n hi => (read g hi).symm)

abbrev route := SliceField.limit

theorem maximum (r : 0 ≤ R) (e : ∀ n, Axis n → ℝ) (n : ℕ) :
    ∃ i : Axis n, |coord i| ≤ R ∧ ∀ j : Axis n, |coord j| ≤ R → e n j ≤ e n i := by
  let S := univ.filter (fun i : Axis n => |coord i| ≤ R)
  have h : (0 : Axis n) ∈ S := mem_filter.mpr ⟨mem_univ _,by simpa [coord] using r⟩
  obtain ⟨i,hi,b⟩ := S.exists_max_image (e n) ⟨_,h⟩
  exact ⟨i,(mem_filter.mp hi).2,fun j p => b _ (mem_filter.mpr ⟨mem_univ _,p⟩)⟩

theorem perturb {F : ∀ n, Axis n → ℝ}
    (r : 0 ≤ R) (h : Continuous g) (k : ∀ x, R < |x| → g x = 0)
    (b : ∀ n i, R < |coord i| → F n i = 0)
    (v : ∀ (i : Times) (s : ℝ), Tendsto (fun n => coord (i n)) route (𝓝 s) →
      Tendsto (fun n => F n (i n)) route (𝓝 (g s))) :
    Tendsto (fun n => ∑ i : Axis n, spacing n * F n i) route (𝓝 (∫ x, g x)) := by
  let e (n : ℕ) (i : Axis n) := |F n i - g (coord i)| / weight (coord i)
  choose i hi mi using maximum r e
  obtain ⟨s,_,hs⟩ := (isCompact_Icc (a := -R) (b := R)).ultrafilter_le_nhds'
    ((Ultrafilter.of QuarticTori.sizes).map (fun n => coord (i n))) (by
      rw [Ultrafilter.mem_map]
      exact Eventually.of_forall fun n => abs_le.mp (hi n))
  rw [Ultrafilter.coe_map] at hs
  have a : Tendsto (fun n => coord (i n)) route (𝓝 s) := hs
  have w : Continuous weight := by unfold weight; fun_prop (disch := intros; positivity)
  have t : Tendsto (fun n => e n (i n)) route (𝓝 0) := by
    simpa only [e,Function.comp_def, Pi.div_apply,sub_self,abs_zero,zero_div] using!
      (((v i s a).sub ((h.tendsto s).comp a)).abs.div ((w.tendsto s).comp a) (wp s).ne')
  have d (n : ℕ) : |(∑ j, spacing n * F n j) - ∑ j : Axis n, spacing n * g (coord j)| ≤
      4 * e n (i n) := by
    have p : 0 ≤ e n (i n) := div_nonneg (abs_nonneg _) (wp _).le
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (BulkDistribution.total n) p)
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [← mul_sub, abs_mul, abs_of_pos (spacing_pos n), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (spacing_pos n).le
    rcases le_or_gt |coord j| R with c|c
    · rw [mul_comm]
      exact (div_le_iff₀ (wp _)).mp (mi n j c)
    rw [b n j c,k _ c,sub_self,abs_zero]
    exact mul_nonneg (wp _).le p
  have z : Tendsto (fun n => (∑ j, spacing n * F n j) -
      ∑ j : Axis n, spacing n * g (coord j)) route (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    exact squeeze_zero (fun _ => abs_nonneg _) d (by simpa using t.const_mul 4)
  have c := (riemann r h k).mono_left ((SchwingerLimit.refines _).trans QuarticTori.large)
  simpa only [sub_add_cancel,zero_add] using z.add c

end
end FromAxioms.SliceMesh
