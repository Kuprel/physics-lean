import checks.CheckEnergyBounds
import math.EnergyUVReading
import math.LaplaceQuadratic

/-!
# Growth of the mass measure of the matched energy

Only the ultraviolet normalization and the Wilson positivity laws enter.
Every fixed relative interval at high mass eventually meets the support.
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

open Real FreeStress

theorem reading_uv :
    Tendsto (fun t => t^2 * energyReading M t) (𝓝[>] 0) (𝓝 (amplitude G.val/720)) :=
  (admissible M).power.reading_uv M.uv_excess

theorem growth :
    Tendsto (fun R => (masses M).real (Iic R)/R^2) atTop
      (𝓝 ((Module.finrank ℝ G.val.lieAlgebra:ℝ)/(480*π^4))) := by
  have v := LaplaceCount.quadratic (represents M) (div_pos M.amplitude_positive
    (by norm_num : (0:ℝ) < 720)) (reading_uv M)
  convert v using 2
  rw [amplitude]
  ring

theorem relative {c : ℝ} (p : 1 < c) :
    Tendsto (fun R => (masses M).real (Ioc R (c*R))/R^2) atTop
      (𝓝 ((amplitude G.val/1440)*(c^2-1))) := by
  have g : Tendsto (fun R => (masses M).real (Iic R)/R^2) atTop
      (𝓝 (amplitude G.val/1440)) := by
    convert growth M using 2
    rw [amplitude]
    ring
  have q := zero_lt_one.trans p
  rw [mul_sub,mul_one]
  apply (((g.comp (tendsto_id.const_mul_atTop q)).mul_const (c^2)).sub g).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R w
  have d := ((represents M).finite 1 zero_lt_one).measure_ge_lt_top (exp_pos (-(c*R)))
  have f : masses M (Iic (c*R)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top d.ne (measure_mono ?_)
    intro y v
    change exp (-(c*R)) ≤ exp (-1*y)
    rw [neg_one_mul]
    exact exp_le_exp.mpr (neg_le_neg v)
  have j := Iic_subset_Iic.mpr (le_mul_of_one_le_left w.le p.le)
  simp only [Function.comp_apply,id_eq,← Iic_sdiff_Iic,measureReal_sdiff j measurableSet_Iic f]
  field_simp

theorem relative_support {c : ℝ} (p : 1 < c) :
    ∀ᶠ R in atTop, (Ioc R (c*R) ∩ (masses M).support).Nonempty := by
  have v := M.amplitude_positive
  have w : 0 < (amplitude G.val/1440)*(c^2-1) :=
    mul_pos (by positivity) (sub_pos.mpr (one_lt_pow₀ p (by decide)))
  filter_upwards [(relative M p).eventually (lt_mem_nhds w)] with R h
  apply Measure.nonempty_inter_support_of_pos
  apply pos_of_ne_zero
  intro e
  simpa [Measure.real,e] using (show (0:ℝ) < (masses M).real (Ioc R (c*R))/R^2 from h)

theorem unbounded : ¬ BddAbove (masses M).support := by
  rintro ⟨B,h⟩
  obtain ⟨R,p,x,u,v⟩ := ((eventually_gt_atTop B).and
    (relative_support M (show (1:ℝ) < 2 by norm_num))).exists
  exact ((p.trans u.1).not_ge (h v))

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.reading_uv
#print axioms WilsonPublicCheck.Energy.growth
#print axioms WilsonPublicCheck.Energy.relative
#print axioms WilsonPublicCheck.Energy.relative_support
#print axioms WilsonPublicCheck.Energy.unbounded
