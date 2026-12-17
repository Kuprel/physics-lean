import FromAxioms.RecordSignals
import FromAxioms.MatterCalibration
import FromAxioms.RindlerThermometer
import FromAxioms.KMSCount
import FromAxioms.Thermal

/-!
# A two-level thermometer coupled to an accelerated scalar mode

Use the same matrix element in both directions. Absorption and
emission have the two vacuum orderings of the mode operators. Compute
their rates before calibrating the detector. At equilibrium a two-level
Gibbs population has zero net current. A single positive gap fixes the
temperature, and the result works at every positive gap.

For the continuum scalar, finite packets need not have an exact
single-frequency ratio. The two vacuum contractions of packets with
shrinking frequency bands have the asserted limiting ratio.
-/

namespace FromAxioms.HorizonReadings
noncomputable section
open Real SourceNode RecordSignals RindlerThermometer
open ModeCount RindlerMixing

variable {h k c a ω T g : ℝ}

/-- Excitation absorbs a quantum. The reverse transition emits one.
The vacuum is the constant polynomial. -/
def up (g c a ω : ℝ) := g^2 * number c a ω

def down (g c a ω : ℝ) :=
  let s := frequency c a ω
  g^2 * (MvPolynomial.constantCoeff
    ((lower false true (α s) (β s) * raise false true (α s) (β s)) 1)).re

theorem spontaneous (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) (g : ℝ) :
    down g c a ω = g^2 * (1 + number c a ω) := by
  have eq := RindlerThermometer.canonical hc ha hw
  dsimp only at eq
  rw [sub_eq_iff_eq_add] at eq
  simp only [down, eq, LinearMap.add_apply, Module.End.one_apply, map_add,
    map_one, Complex.add_re, Complex.one_re, number, occupation]

/-- Least positive imaginary proper-time period of the worldline
correlator, characterized away from coincident real times. -/
def Least (c a P : ℝ) : Prop :=
  IsLeast {b : ℝ | 0 < b ∧ ∀ s : ℝ, s ≠ 0 →
    Unruh.vacuumOnWorldline c a (s + b * Complex.I) =
      Unruh.vacuumOnWorldline c a s} P

theorem least_period (hc : 0 < c) (ha : 0 < a) : Least c a (2 * π * c / a) := by
  refine ⟨⟨by positivity,fun t _ => Unruh.vacuumOnWorldline_periodic c a hc.ne' ha.ne' t⟩,?_⟩
  rintro b ⟨hb,he⟩
  by_contra! h
  exact (Unruh.vacuumOnWorldline_no_smaller_period c a b hc ha hb h 1 one_ne_zero).2.2
    (he 1 one_ne_zero)

theorem rates (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) (hg : g ≠ 0) :
    0 < up g c a ω ∧ 0 < down g c a ω ∧
    ∀ P, Least c a P → up g c a ω / down g c a ω = exp (-(P * ω)) := by
  have pos : 0 < 2 * π * (c * ω) / a := by positivity
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr pos)
  rw [up, spontaneous hc ha hw, count hc ha hw]
  refine ⟨by positivity, by positivity, fun P hp => ?_⟩
  rw [IsLeast.unique hp (least_period hc ha), exp_neg,
    show 2 * π * c / a * ω = 2 * π * (c * ω) / a by ring]
  generalize hx : exp (2 * π * (c * ω) / a) = x at he ⊢
  have hx' : 0 < x := by linarith
  rw [show 1 + 1 / (x - 1) = x / (x - 1) by field_simp; ring]
  field_simp

def levels (h ω : ℝ) (b : Bool) : ℝ := if b then h * ω else 0

/-- No net transfer of population at the trial temperature. -/
def balanced (h k g c a ω T : ℝ) : Prop :=
  Thermal.gibbs (levels h ω) k T false * up g c a ω =
    Thermal.gibbs (levels h ω) k T true * down g c a ω

theorem calibration (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) (hg : g ≠ 0) :
    balanced h k g c a ω T ↔
      up g c a ω / down g c a ω = exp (-(h * ω) / (k * T)) := by
  have hd := (rates hc ha hw hg).2.1
  have hz := (Thermal.partition_pos (levels h ω) k T).ne'
  simp only [balanced, Thermal.gibbs, levels, Bool.false_eq_true, ↓reduceIte, neg_zero,
    zero_div, exp_zero, div_eq_iff hd.ne']
  constructor <;> intro he
  · apply mul_left_cancel₀ (inv_ne_zero hz)
    simpa only [div_eq_mul_inv, one_mul, mul_left_comm, mul_comm, mul_assoc] using he
  · rw [he]
    ring

/-- The detector has zero population current precisely at the
temperature of the field. No calibration equation is assumed. -/
theorem equilibrium (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (ha : 0 < a)
    (hw : 0 < ω) (hg : g ≠ 0) (ht : 0 < T) :
    balanced h k g c a ω T ↔ T = h * a / (2 * π * c * k) := by
  rw [calibration hc ha hw hg]
  constructor
  · intro hi
    exact PhysicalInputs.temperature_of_correlator _ _ _ _ _ _ hc ha hk.ne' rfl
      (MatterCalibration.thermometer _ ht hk hw hi (rates hc ha hw hg).2.2)
  · intro he
    rw [(rates hc ha hw hg).2.2 _ (least_period hc ha), he]
    congr 1
    field_simp

/-- One and the same temperature balances all positive gaps and
all nonzero couplings. -/
theorem common_temperature (hh : 0 < h) (hk : 0 < k) (hc : 0 < c) (ha : 0 < a) :
    ∃! T, 0 < T ∧ ∀ ω : ℝ, 0 < ω → ∀ g : ℝ, g ≠ 0 → balanced h k g c a ω T := by
  have pos : 0 < h * a / (2 * π * c * k) := by positivity
  exact ⟨_, ⟨pos, fun _ hw _ hg => (equilibrium hh hk hc ha hw hg pos).mpr rfl⟩,
    fun T ht => (equilibrium hh hk hc ha one_pos one_ne_zero ht.1).mp
      (ht.2 1 one_pos 1 one_ne_zero)⟩

/-- If the contact strengths are unrelated the conclusion can fail. -/
theorem unequal_contacts (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) :
    up 2 c a ω / down 1 c a ω ≠ exp (-(2 * π * c / a * ω)) := by
  have u := rates hc ha hw one_ne_zero
  rw [← u.2.2 _ (least_period hc ha)]
  intro eq
  have e := (div_left_inj' u.2.1.ne').mp eq
  have hu := u.1
  norm_num [up] at hu e
  linarith

section Continuum
open MeasureTheory Set Filter Topology VacuumModes ThermalDensity ThermalPacket
variable {b δ : ℝ}

/-- Both null frequencies lie in a small interval. Their sum is in
the detector's acceptance band. -/
def band (P : Packet b) (ω δ : ℝ) :=
  ∀ v, P.f v ≠ 0 → ω ≤ energy v ∧ energy v ≤ ω + δ

theorem narrow (hb : 0 < b) (hw : 0 < ω) (hd : 0 < δ) :
    ∃ P : Packet b, band P ω δ := by
  let I := Ioc (ω / 2) (ω / 2 + δ / 2)
  let S := I ×ˢ I
  have mi : MeasurableSet I := measurableSet_Ioc
  have ms : MeasurableSet S := mi.prod mi
  have vol : quadrant.real S = δ / 2 * (δ / 2) := by
    have sub : I ⊆ Ioi (0 : ℝ) := fun _ hv => lt_trans (by positivity) hv.1
    rw [measureReal_def, quadrant, Measure.prod_prod, Measure.restrict_apply mi,
      inter_eq_left.mpr sub, volume_Ioc, add_sub_cancel_left, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  let w := (δ / 2)⁻¹
  let f := S.indicator (fun _ => (w : ℂ))
  have norm (v) : ‖f v‖^2 = S.indicator (fun _ => w^2) v := by
    by_cases h : v ∈ S <;> simp [f, h, Complex.norm_real, sq_abs]
  refine ⟨⟨f, measurable_const.indicator ms, ?_, ?_⟩, ?_⟩
  · simp_rw [norm]
    rw [integral_indicator_const _ ms, vol, smul_eq_mul]
    unfold w
    field_simp
  · refine ((density_integrable hb hb).mul_const (w^2) |>.indicator ms).congr ?_
    filter_upwards with v
    rw [norm]
    by_cases h : v ∈ S <;> simp [h]
  · intro v hv
    change S.indicator (fun _ => (w : ℂ)) v ≠ 0 at hv
    have mem : v ∈ S := Set.mem_of_indicator_ne_zero hv
    obtain ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩ := mem
    unfold energy
    constructor <;> linarith

/-- Real part of the two continuum vacuum contractions. -/
def packetRatio (ha : 0 < a) (P : Packet (period a)) :=
  (FieldPolynomials.vacuum (KMSCount.bStar ha P (KMSCount.b ha P 1))).re /
    (FieldPolynomials.vacuum (KMSCount.b ha P (KMSCount.bStar ha P 1))).re

theorem packet_bounds (ha : 0 < a) (P : Packet (period a)) (hp : band P ω δ) :
    exp (-(period a * (ω + δ))) ≤ packetRatio ha P ∧
    packetRatio ha P ≤ exp (-(period a * ω)) := by
  have hb := KMSBoundary.period_pos ha
  have hd := finite_zero hb P
  have pos : 0 < ∫ v, power P 0 v ∂quadrant := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae ?_) (Ne.symm (nonzero hb P 0 hd))
    filter_upwards [energy_pos] with v hv
    exact mul_nonneg (density_pos hb 0 hv).le (sq_nonneg _)
  rw [packetRatio, (KMSCount.weights ha P).1, (KMSCount.weights ha P).2,
    Complex.ofReal_re, Complex.ofReal_re, le_div_iff₀ pos, div_le_iff₀ pos,
    ← integral_const_mul, ← integral_const_mul]
  have bounds : ∀ᵐ v ∂quadrant,
      exp (-(period a * (ω + δ))) * power P 0 v ≤ power P (period a) v ∧
      power P (period a) v ≤ exp (-(period a * ω)) * power P 0 v := by
    filter_upwards [energy_pos] with v hv
    by_cases hf : P.f v = 0
    · simp [power, hf]
    have nz := mul_nonneg (density_pos hb 0 hv).le (sq_nonneg ‖P.f v‖)
    have eq : power P (period a) v = exp (-(period a * energy v)) * power P 0 v := by
      simp only [power, density, boltz, neg_mul, neg_zero, zero_mul, exp_zero]
      ring
    rw [eq]
    exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (hp v hf).2 hb.le))) nz,
      mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (neg_le_neg (mul_le_mul_of_nonneg_left (hp v hf).1 hb.le))) nz⟩
  exact ⟨integral_mono_ae (hd.const_mul _) P.finite (bounds.mono fun _ h => h.1),
    integral_mono_ae P.finite (hd.const_mul _) (bounds.mono fun _ h => h.2)⟩

theorem packet_limit (ha : 0 < a) (hw : 0 < ω) :
    ∃ P : ℕ → Packet (period a),
      (∀ n, band (P n) ω (1 / ((n:ℝ)+1))) ∧
      Tendsto (fun n => packetRatio ha (P n)) atTop (𝓝 (exp (-(period a * ω)))) := by
  choose P hp using fun n : ℕ => narrow (KMSBoundary.period_pos ha) hw
    (by positivity : 0 < 1 / ((n:ℝ)+1))
  refine ⟨P,hp,?_⟩
  have ht := (((tendsto_one_div_add_atTop_nhds_zero_nat.const_add ω).const_mul
    (period a)).neg).rexp
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht tendsto_const_nhds
    (fun n => (packet_bounds ha _ (hp n)).1) (fun n => (packet_bounds ha _ (hp n)).2)

end Continuum

/-- Proper-time conversion of the continuum frequencies. -/
theorem continuum (hc : 0 < c) (ha : 0 < a) (hw : 0 < ω) (hg : g ≠ 0) :
    ∃ P : ℕ → ThermalPacket.Packet (VacuumModes.period (a/c)),
      (∀ n, band (P n) ω (1 / ((n:ℝ)+1))) ∧
      Filter.Tendsto (fun n => packetRatio (div_pos ha hc) (P n))
        Filter.atTop (nhds (up g c a ω / down g c a ω)) := by
  rw [(rates hc ha hw hg).2.2 _ (least_period hc ha),
    show 2 * π * c / a = VacuumModes.period (a/c) by
      unfold VacuumModes.period
      field_simp]
  exact packet_limit (div_pos ha hc) hw

variable {F X E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {D : Experiment F X E}

/-- Use the maximum attainable signal speed for the proper-time
conversion. The least period, two field rates and equilibrium
calibration are conclusions of the calculation. -/
theorem thermometry (fwd : A20 D.elapsed) (bound : A21 D.elapsed D.distance)
    (trials : A21.trials D) (hh : 0 < h) (hk : 0 < k) (ha : 0 < a)
    (hw : 0 < ω) (hg : g ≠ 0) :
    let c := D.limit
    0 < c ∧ IsGreatest D.speeds c ∧ Least c a (2 * π * c / a) ∧
    0 < up g c a ω ∧ 0 < down g c a ω ∧
    (∀ P, Least c a P → up g c a ω / down g c a ω = exp (-(P * ω))) ∧
    (∀ T, balanced h k g c a ω T ↔
      up g c a ω / down g c a ω = exp (-(h * ω) / (k * T))) ∧
    ∃! T, 0 < T ∧ ∀ ν : ℝ, 0 < ν → ∀ r : ℝ, r ≠ 0 → balanced h k r c a ν T := by
  obtain ⟨hc,top,_⟩ := RecordSignals.maximum fwd bound trials
  obtain ⟨hu,hd,field⟩ := rates hc ha hw hg
  exact ⟨hc, top, least_period hc ha, hu, hd, field, fun _ => calibration hc ha hw hg,
    common_temperature hh hk hc ha⟩

/-- Recover the original temperature predicate as well as existence
and uniqueness of the equilibrium for any one working detector. -/
theorem horizon_temperature (fwd : A20 D.elapsed) (bound : A21 D.elapsed D.distance)
    (trials : A21.trials D) (hh : 0 < h) (hk : 0 < k) (ha : 0 < a)
    (hw : 0 < ω) (hg : g ≠ 0) :
    let c := D.limit
    let θ := h * a / (2 * π * c * k)
    0 < θ ∧ balanced h k g c a ω θ ∧
      PhysicalInputs.ThermalReading (Unruh.vacuumOnWorldline c a) θ h k ∧
      ∀ T, 0 < T → balanced h k g c a ω T → T = θ := by
  obtain ⟨hc,_,_,_,_,field,inst,_⟩ := thermometry fwd bound trials hh hk ha hw hg
  have pos : 0 < h * a / (2 * π * D.limit * k) := by positivity
  have contact := (equilibrium hh hk hc ha hw hg pos).mpr rfl
  exact ⟨pos,contact,
    MatterCalibration.thermometer _ pos hk hw ((inst _).mp contact) field,
    fun _ ht test => (equilibrium hh hk hc ha hw hg ht).mp test⟩

end
end FromAxioms.HorizonReadings
