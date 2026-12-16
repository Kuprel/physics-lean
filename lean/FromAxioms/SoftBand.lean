import FromAxioms.SoftRecoil

/-!
# Photon modes between a regulator and an energy resolution

Azimuthal symmetry and the vanishing second polarization reduce the
one-photon space to two coordinates u = cos θ and photon energy.
The invariant density is absorbed in the profile, so the norm uses
du dω. All bands live in a single Hilbert space.
-/
namespace FromAxioms.SoftRadiation
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace

abbrev Modes := Lp ℂ 2 (volume : Measure (ℝ × ℝ))
def band (a b : ℝ) := Icc (-1:ℝ) 1 ×ˢ Icc a b
def rate (m p e : ℝ) := ∫ u in Icc (-1:ℝ) 1, angular m p e u

def profile (m p e a b : ℝ) := (band a b).indicator (fun x =>
  ((e*p*√(1-x.1^2)/(energy m p-p*x.1) / √(8*π^2*x.2) : ℝ) : ℂ))

theorem measurable_band (a b : ℝ) : MeasurableSet (band a b) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem profile_meas (m p e a b : ℝ) : Measurable (profile m p e a b) := by
  apply Measurable.indicator _ (measurable_band a b)
  fun_prop

variable {m a b : ℝ}

theorem power (m p e : ℝ) (ha : 0 < a) (b : ℝ) :
    (fun x => ‖profile m p e a b x‖^2) =
      (band a b).indicator (fun x => angular m p e x.1 * x.2⁻¹) := by
  funext x
  by_cases hx : x ∈ band a b
  · have hw := ha.trans_le hx.2.1
    rw [profile,indicator_of_mem hx,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,
      sq_abs,div_pow,Real.sq_sqrt (by positivity),angular]
    rw [div_mul_eq_div_div,div_eq_mul_inv _ x.2]
  · simp [profile,hx]

theorem angular_cont (hm : 0 < m) (p e : ℝ) :
    ContinuousOn (angular m p e) (Icc (-1:ℝ) 1) := by
  unfold angular
  apply ContinuousOn.div_const
  apply ContinuousOn.pow
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun _ h => (denominator hm _ h).ne')

theorem finite (hm : 0 < m) (ha : 0 < a) (p e b : ℝ) :
    MemLp (profile m p e a b) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (profile_meas _ _ _ _ _).aestronglyMeasurable,
    power _ _ _ ha,integrable_indicator_iff (measurable_band a b),IntegrableOn,band,
    Measure.volume_eq_prod,← Measure.prod_restrict]
  have hc : ContinuousOn (fun x : ℝ => x⁻¹) (Icc a b) :=
    continuousOn_id.inv₀ (fun x hx => (ha.trans_le hx.1).ne')
  exact (angular_cont hm p e).integrableOn_Icc.mul_prod hc.integrableOn_Icc

def packet (hm : 0 < m) (ha : 0 < a) (p e b : ℝ) : Modes :=
  (finite hm ha p e b).toLp _

theorem packet_value (hm : 0 < m) (ha : 0 < a) (p e b : ℝ) :
    ⇑(packet hm ha p e b) =ᵐ[volume] profile m p e a b :=
  (finite hm ha p e b).coeFn_toLp


theorem packet_inner (hm : 0 < m) (ha : 0 < a) (hab : a ≤ b) (p e : ℝ) :
    ⟪packet hm ha p e b,packet hm ha p e b⟫_ℂ =
      ((rate m p e * log (b/a) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  calc
    _ = ∫ x, ((‖profile m p e a b x‖^2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      filter_upwards [packet_value hm ha p e b] with x hx
      rw [hx,inner_self_eq_norm_sq_to_K,Complex.ofReal_pow]
      rfl
    _ = _ := by
      rw [integral_complex_ofReal,power _ _ _ ha,integral_indicator (measurable_band _ _),
        band,Measure.volume_eq_prod,← Measure.prod_restrict,
        integral_prod_mul (angular m p e) (fun x => x⁻¹),rate]
      rw [integral_Icc_eq_integral_Ioc (x := a),← intervalIntegral.integral_of_le hab,
        integral_inv (by rw [Set.uIcc_of_le hab]; exact fun h => ha.not_ge h.1)]

theorem packet_cut (hm : 0 < m) (ha : 0 < a) {d : ℝ} (h : d ≤ b) (p e : ℝ) :
    ⇑(packet hm ha p e d) =ᵐ[volume]
      {x : ℝ × ℝ | x.2 ≤ d}.indicator ⇑(packet hm ha p e b) := by
  filter_upwards [packet_value hm ha p e d, packet_value hm ha p e b] with x hd hb
  by_cases hx : x ∈ {x : ℝ × ℝ | x.2 ≤ d}
  · rw [hd,indicator_of_mem hx,hb]
    change x.2 ≤ d at hx
    simp only [profile,band,Set.indicator,mem_prod,mem_Icc,hx,hx.trans h]
  · rw [hd,indicator_of_notMem hx]
    change ¬x.2 ≤ d at hx
    apply indicator_of_notMem (s := band a d)
    exact fun hxd => hx hxd.2.2

theorem rate_pos (hm : 0 < m) {p e : ℝ} (hp : p ≠ 0) (he : e ≠ 0) :
    0 < rate m p e := by
  have hn : 0 ≤ angular m p e := fun u => by unfold angular; positivity
  apply (integral_pos_iff_support_of_nonneg hn (angular_cont hm p e).integrableOn_Icc).2
  have hs : Ioo (-1:ℝ) 1 ⊆ Function.support (angular m p e) := by
    intro u hu
    have h : 0 < 1-u^2 := by nlinarith [mul_pos (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)]
    have hd := denominator hm p (Ioo_subset_Icc_self hu)
    change angular m p e u ≠ 0
    unfold angular
    positivity
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioo,inter_eq_left.mpr Ioo_subset_Icc_self]
  exact isOpen_Ioo.measure_pos _ (Set.nonempty_Ioo.mpr (by norm_num))


end
end FromAxioms.SoftRadiation
