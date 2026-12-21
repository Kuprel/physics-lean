import checks.CheckEnergySites

/-!
# Laplace positivity of the Wilson energy profile

Use the original matched energy correlation. The plateau drops
out of differences in the two time readings.
-/
namespace WilsonPublicCheck.Energy
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open RadialEnergy Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

open WilsonInvariant
theorem kernel : SignedKernel (lateral M) := by
  have b : (0:Axis) ∈ side timeAxis := by decide
  have u (r t : ℝ) (p : 0 < t) : ContinuousAt M.data.density (Quartic.point timeAxis 0 t r) := by
    have z : Quartic.point timeAxis 0 t r ∈ above timeAxis := by
      change 0 < Quartic.point timeAxis 0 t r timeAxis
      rwa [Quartic.point_time b]
    exact (M.data.density_balance.regular _ z).continuousAt
  refine ⟨lateral_positive M,?_,?_,?_⟩
  · simp only [lateral,Quartic.point,zero_smul,add_zero]
    exact M.data.density_anti
  · intro r t p
    have c : Continuous (fun x => Quartic.point timeAxis 0 x r) := by
      unfold Quartic.point spine
      fun_prop
    exact (u r t p).comp (f:=fun x => Quartic.point timeAxis 0 x r) c.continuousAt
  intro t p
  have c : Continuous (Quartic.point timeAxis 0 t) := by
    unfold Quartic.point
    fun_prop
  exact continuous_iff_continuousAt.mpr fun r =>
    (u r t p).comp (f:=Quartic.point timeAxis 0 t) c.continuousAt

theorem lateral_formula (t : ℝ) (p : 0 < t) (r : ℝ) :
    lateral M t r = M.plateau + M.radialData.response t r := by
  have v := Quartic.radial_response M.data.density_balance M.data.density_positive
    M.data.density_anti M.density_limit (fun _ h => M.density_above h)
    M.covariant_density (show (0:Axis) ∈ side timeAxis by decide) p r
  exact sub_eq_iff_eq_add'.mp v

theorem power (s t : ℝ) (p : 0 < s) (h : s ≤ t) :
    M.radialData.Y t ≤ (s/t)^6*M.radialData.Y s := by
  rw [M.radial_excess p,M.radial_excess (p.trans_le h)]
  exact (M.energy_power.choose_spec.2.2 s t p h).2

theorem spatial_drops {h : ℝ} (e : 0 ≤ h) :
    Tests (fun t r => M.radialData.response t r - M.radialData.response (t+h) r) :=
  (kernel M).tests.constant_shift e M.plateau _ (lateral_formula M)

theorem spatial_continuous (t : ℝ) (p : 0 < t) : Continuous (M.radialData.response t) := by
  have v : Continuous (fun s => lateral M t s - M.plateau) :=
    ((kernel M).space t p).sub continuous_const
  refine v.congr fun s => ?_
  rw [lateral_formula M t p,add_sub_cancel_left]

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.kernel
#print axioms WilsonPublicCheck.Energy.lateral_formula
#print axioms WilsonPublicCheck.Energy.power
#print axioms WilsonPublicCheck.Energy.spatial_drops
#print axioms WilsonPublicCheck.Energy.spatial_continuous
