import FromAxioms.OrderFlux

/-!
# Lorentz covariance of the retarded commutator

First close the central gap. The two equal-time surface terms cancel.
Then remove the other imaginary depths and integrate the boost
identity on the Schwartz tests.
-/
namespace FromAxioms.OrderCut
open Function Filter Topology MeasureTheory Finset Complex
open SectionDecay (Times Tests q)
open TimeKernel (J)
open TimeVariation (current slot gen correction)
open SliceSmooth (space)
open PlaneAction (boost)
open PlaneWard (variation vary)
open ScalarTransfer (Model)
open SmearFourth (Weak)
noncomputable section
variable (c : OrderCut) {t y δ : ℝ} {ht : Weak t} (A : Model ht)

def change (b : Bool) (F : Tests c.size) (y δ : ℝ) :=
  ∑ m, (J (c.restricted A b δ) (slot m gen F) y -
    I * (c.depths y δ m : ℂ) * J (c.restricted A b δ) (slot m space F) y)

theorem change_cont (b : Bool) (F : Tests c.size) (p : 0 < y) (u : y ≤ 1) :
    Continuous (c.change A b F y) := by
  have h (G : Tests c.size) : Continuous (fun δ => J (c.restricted A b δ) G y) :=
    (c.continuous_J A b p u).comp (f := fun δ => (δ,G)) (continuous_id.prodMk continuous_const)
  unfold change
  apply continuous_finsetSum
  intro i _
  have d : Continuous (fun δ => I * (c.depths y δ i : ℂ)) := by
    simp only [depths,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    fun_prop
  have e := (h (slot i gen F)).sub (d.mul (h (slot i space F)))
  exact e

theorem regular_J (b : Bool) (F : Tests c.size) (p : 0 < y) (a : 0 < δ) :
    J (c.restricted A b δ) F y =
      ∫ r in c.window b, TimeSample.sample A (c.depths y δ) F r := by
  rw [c.integral]
  simp_rw [c.positive A a _ p,TimeSample.sample]

theorem change_flux (h : 2*t ≤ UniformClustering.radius) (b : Bool) (F : Tests c.size)
    (p : 0 < y) (a : 0 < δ) :
    (∫ r in c.window b, (current A (c.ordered p a) F).total r) = c.change A b F y δ := by
  have v := c.ordered p a
  simp_rw [TimeVariation.divergence A h v]
  rw [integral_finsetSum _ fun i _ => (TimeVariation.integrable A v F i).integrableOn]
  apply sum_congr rfl
  intro m _
  have l (G : Tests c.size) : IntegrableOn (TimeSample.sample A (c.depths y δ) G) (c.window b) :=
    (TimeSample.decay A v _).integrable.integrableOn
  unfold correction
  rw [integral_sub (l _) ((l _).const_mul _),integral_const_mul,
    c.regular_J A b _ p a,c.regular_J A b _ p a]

theorem close_gap (h : 2*t ≤ UniformClustering.radius) (F : Tests c.size)
    (p : 0 < y) (u : y ≤ 1) :
    c.change A true F y 0 - c.change A false (F ∘ c.flip) y 0 = 0 := by
  have e := (c.change_cont A true F p u).sub (c.change_cont A false (F ∘ c.flip) p u)
  refine tendsto_nhds_unique_of_eventuallyEq
    ((e.tendsto 0).mono_left nhdsWithin_le_nhds) (c.cancel A p u F) ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have a : 0 < δ := hδ
  let L := current A (c.ordered p a) F
  let R := current A (c.ordered p a) (F ∘ c.flip)
  have s (r : Times c.size) :
      (c.difference A p F δ).total r = L.total r - (R.relabel c.flip).total r := by
    simp only [difference,pos,if_pos a,TimeFlux.Current.total_sub,L,R]
  simp_rw [s]
  rw [integral_sub L.integrable.integrableOn (R.relabel c.flip).integrable.integrableOn]
  simp_rw [TimeFlux.Current.total_relabel]
  rw [c.flip_integral]
  exact congrArg₂ (· - ·) (c.change_flux A h true F p a).symm
    (c.change_flux A h false (F ∘ c.flip) p a).symm

theorem change_limit (b : Bool) (F : Tests c.size) :
    Tendsto (fun y => c.change A b F y 0) (𝓝[>] 0)
      (𝓝 (variation boost (c.form A b) F)) := by
  refine tendsto_finsetSum univ fun m _ => ?_
  have d : Tendsto (fun y : ℝ => I * (c.depths y 0 m : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have e : Continuous (fun y : ℝ => I * (c.depths y 0 m : ℂ)) := by
      unfold depths; fun_prop
    simpa [depths] using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa only [zero_mul,sub_zero,slot,gen] using (c.parallel A b (slot m gen F)).sub
    (d.mul (c.parallel A b (slot m space F)))

theorem ward (h : 2*t ≤ UniformClustering.radius) (F : Tests c.size) :
    variation boost (c.form A true) F -
      variation boost (c.form A false) (F ∘ c.flip) = 0 := by
  refine tendsto_nhds_unique_of_eventuallyEq
    ((c.change_limit A true F).sub (c.change_limit A false (F ∘ c.flip))) tendsto_const_nhds ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ) < 1)] with y hy
  exact c.close_gap A h F hy.1 hy.2

def retarded (F : Tests c.size) := c.form A true F - c.form A false (F ∘ c.flip)

theorem invariant (h : 2*t ≤ UniformClustering.radius) (F : Tests c.size) (a : ℝ) :
    c.retarded A (vary boost a F) = c.retarded A F := by
  let f := fun b => c.retarded A (vary boost b F)
  have d (b : ℝ) : HasDerivAt f 0 b := by
    rw [← c.ward A h (vary boost b F)]
    exact (PlaneWard.derivative boost (c.form A true) F b).sub
      (PlaneWard.derivative boost (c.form A false) (F ∘ c.flip) b)
  have e : vary boost 0 F = F := funext fun j => boost.pull_zero (F j)
  exact (is_const_of_deriv_eq_zero (fun b => (d b).differentiableAt)
    (fun b => (d b).deriv) a 0).trans (congrArg (c.retarded A) e)

end
end FromAxioms.OrderCut
