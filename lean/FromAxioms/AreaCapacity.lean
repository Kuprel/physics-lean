import FromAxioms.Shannon
import FromAxioms.LightSheets
import FromAxioms.Unruh

/-!
# When does area bound the number of distinguishable states?

Use c = k_B = 1, so one Planck area is G ℏ and entropy is measured in nats.
A record of W alternatives is made by choosing uniformly between W preparations
that a single measurement can distinguish. Only the record has W levels by
construction. We do not assume a finite number of levels for the region.

Theorem `area_limited_information` (H) gives two sufficient conditions.
The first uses a light sheet starting outside the matter.
The second uses the cost of transferring entropy to a
Schwarzschild hole. The existence of the required process for a region is a
physical hypothesis. A closed surface alone does not supply it. See Bousso,
hep-th/0203101, sections II, IV and VI. The obstruction for large spatial
balls is stated for readable bits, independently of any matter model.
-/

namespace FromAxioms.AreaCapacity

open Set MeasureTheory Real Filter Topology
open FromAxioms.LightSheets FromAxioms.Raychaudhuri

/-- The entropy of the classical record of a uniformly chosen message. -/
noncomputable def recordEntropy (W : ℕ) : ℝ :=
  Shannon.stateEntropy 1 (Shannon.equalLevels W) (Shannon.levelRead W)

theorem record_entropy {W : ℕ} (hW : 0 < W) : recordEntropy W = log W := by
  rw [recordEntropy, Shannon.equal_levels_entropy 1 W hW, one_mul]

/-- Any perfect readout has exactly this entropy when the inputs are
equiprobable, regardless of the dimension of the system carrying them. Here the
readout is only a table of odds `P i j`, the chance of outcome `j` on input `i`.
`perfect_readout_states` states it for states and one measurement of the setting. -/
theorem perfect_readout {W : ℕ} (hW : 0 < W) (P : Fin W → Fin W → ℝ)
    (hit : ∀ i, P i i = 1) (miss : ∀ i j, i ≠ j → P i j = 0) :
    Shannon.shannon 1 (fun j => ∑ i, 1 / (W : ℝ) * P i j) = recordEntropy W := by
  have hu : (fun j => ∑ i, 1 / (W : ℝ) * P i j) = fun _ : Fin W => 1 / (W : ℝ) := by
    funext j
    rw [Finset.sum_eq_single j, hit, mul_one]
    · exact fun i _ hij => by rw [miss i j hij, mul_zero]
    · simp
  rw [hu, record_entropy hW]
  simpa using Shannon.uniform_entropy (ι := Fin W) 1 (by simpa using hW)

/-- **A perfect readout of W states.** Take `W` states `ρ i` of a system with any finite
number of levels and one measurement `E` with `W` outcomes. If the trace rule gives
outcome `i` with certainty on state `i`, and never another outcome, then the equal mixture
of the states, read by that measurement, has the entropy of the record. Only the odds
`tr(ρ i E j)` enter, so the dimension of the system does not matter. -/
theorem perfect_readout_states {n : Type*} [Fintype n] [DecidableEq n] {W : ℕ} (hW : 0 < W)
    (ρ : Fin W → Matrix n n ℂ) (E : Fin W → Matrix n n ℂ)
    (hit : ∀ i, ((ρ i * E i).trace).re = 1)
    (miss : ∀ i j, i ≠ j → ((ρ i * E j).trace).re = 0) :
    Shannon.stateEntropy 1 (∑ i, (1 / (W : ℂ)) • ρ i) E = recordEntropy W := by
  have hodds : (fun j => (((∑ i, (1 / (W : ℂ)) • ρ i) * E j).trace).re) =
      fun j => ∑ i, 1 / (W : ℝ) * ((ρ i * E j).trace).re := by
    funext j
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      show (1 / (W : ℂ)) = ((1 / (W : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [Shannon.state_entropy_eq_shannon, hodds]
  exact perfect_readout hW _ hit miss

/-- The hypotheses of `perfect_readout_states` hold: the `W` levels of a `W`-level system,
read by the level measurement. -/
theorem perfect_readout_levels {W : ℕ} (hW : 0 < W) :
    Shannon.stateEntropy 1 (∑ i : Fin W, (1 / (W : ℂ)) •
      Matrix.single i i (1 : ℂ)) (Shannon.levelRead W) = recordEntropy W := by
  refine perfect_readout_states hW _ _ (fun i => ?_) (fun i j hij => ?_)
  · simp [Shannon.levelRead]
  · simp [Shannon.levelRead, hij]

/-- The equal mixture turns an entropy bound into a bound on the number of messages.
An upper bound on the entropy of one arbitrary distribution would not suffice. -/
theorem count_of_entropy_le {W : ℕ} {b : ℝ} (h : recordEntropy W ≤ b) :
    (W : ℝ) ≤ exp b := by
  rcases W.eq_zero_or_pos with rfl | hW
  · simpa using (exp_pos b).le
  rw [record_entropy hW] at h
  exact (log_le_iff_le_exp (by exact_mod_cast hW)).mp h

/-- `reads W` means that some measurement distinguishes W preparations perfectly.
Even if no maximum was specified, a bound on every finite experiment gives one.
A one-message experiment suffices to ensure that the set is nonempty. -/
theorem finite_capacity {reads : ℕ → Prop} {b : ℝ} (one : reads 1)
    (bound : ∀ W, reads W → (W : ℝ) ≤ exp b) :
    ∃ N : ℕ, IsGreatest {W | reads W} N ∧ (N : ℝ) ≤ exp b := by
  classical
  have hb : ∀ W, reads W → W ≤ ⌊exp b⌋₊ := fun W hw => Nat.le_floor (bound W hw)
  have hn := Nat.findGreatest_spec (hb 1 one) one
  exact ⟨_, ⟨hn, fun W hw => Nat.le_findGreatest (hb W hw) hw⟩, bound _ hn⟩

/-! ## A light sheet starting on an empty cut -/

variable {G ℏ A : ℝ}

/-- The last cross section has nonnegative area, even at a caustic. -/
theorem final_area_nonneg {B : Beam} {L : ℝ} (h : B.Conditions G ℏ L) (hL : 0 < L) :
    0 ≤ B.area L := by
  have hf := nhdsWithin_le_of_mem (Icc_mem_nhdsLT hL)
  have ht := (h.area_continuous L (right_mem_Icc.mpr hL.le)).tendsto.mono_left hf
  apply ge_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hL] with t ht
  exact (h.regular t ⟨ht.1.le, ht.2⟩).le

/-- The record of the equal mixture must actually pass through this sheet.
The initial flux is zero and the initial expansion is nonpositive. The
entropy gradient, Einstein equation and deviation law remain inputs.

`A` is the total initial area of the rays, the integral of `area 0` over the
transverse measure. The structure names no region and no surface, so nothing here
says that `A` is the area of the boundary of the region whose records are counted.
That identification is part of the physical input. `modelCrossing` and
`crossing_exists` show that the hypotheses can hold for any number of messages. -/
structure Crossing (G ℏ A : ℝ) (W : ℕ) where
  X : Type
  [measurable : MeasurableSpace X]
  μ : Measure X
  B : X → Beam
  L : X → ℝ
  rays : ∀ᵐ y ∂μ, (B y).Evolution G ℏ (L y) ∧ 0 < L y ∧
    (B y).s 0 = 0 ∧ expansion (B y).J (B y).V 0 ≤ 0
  hs : Integrable (fun y => (B y).entropy (L y)) μ
  ha : Integrable (fun y => (B y).area 0) μ
  hb : Integrable (fun y => (B y).area (L y)) μ
  area : (∫ y, (B y).area 0 ∂μ) = A
  through : recordEntropy W ≤ ∫ y, (B y).entropy (L y) ∂μ

theorem count_from_light_sheet (hG : 0 < G) (hh : 0 < ℏ) {W : ℕ} (c : Crossing G ℏ A W) :
    (W : ℝ) ≤ exp (A / (4 * (G * ℏ))) := by
  obtain @⟨X, m, μ, B, L, rays, hs, ha, hb, area, through⟩ := c
  let _ := m
  have hc : ∀ᵐ y ∂μ, (B y).Conditions G ℏ (L y) := by
    filter_upwards [rays] with y hy
    exact hy.1.of_empty_cut hG hh hy.2.2.1 hy.2.2.2
  have hend : 0 ≤ ∫ y, (B y).area (L y) ∂μ := by
    apply integral_nonneg_of_ae
    filter_upwards [hc, rays] with y hy ry
    exact final_area_nonneg hy ry.2.1
  have h := light_sheet_bound μ B L hG hh hc hs ha hb
  rw [area] at h
  apply count_of_entropy_le
  exact through.trans (h.trans (div_le_div_of_nonneg_right
    (sub_le_self _ hend) (by positivity)))

/-! ## A model crossing

`Crossing` can be met with any number of messages. The beam below has a curvature tensor
whose tidal matrix along the ray is the identity and the stress that Einstein's equation
with no cosmological term gives it. Its rays start parallel with zero entropy flux and
focus as `cos x`. The flux then grows at the largest rate the gradient condition allows.
Weighting one such ray by `c` gives initial area `c` and `c` times its entropy. This checks
that the hypotheses are consistent. It is not a model of a particular body.

The definitions here repeat `Bekenstein.wedge`, `Bekenstein.modelRiemann` and
`Bekenstein.modelBeam`, because this file does not import `Bekenstein`. A later cleanup
should move one shared model beam into `LightSheets` and use it in both places.
-/

open FromAxioms.Horizon in
/-- The components of the two-form `e_m ∧ e_1` in an adapted frame. -/
def sheetWedge (m a b : Fin 4) : ℝ :=
  (if a = m ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = m then 1 else 0)

theorem sheetWedge_skew (m a b : Fin 4) : sheetWedge m a b = -sheetWedge m b a := by
  unfold sheetWedge
  simp only [and_comm]
  ring

/-- A curvature tensor with the two symmetries, built from two two-forms. -/
def sheetRiemann : Tensor := fun a b c e =>
  sheetWedge 2 a b * sheetWedge 2 c e + sheetWedge 3 a b * sheetWedge 3 c e

theorem sheet_symmetries : RiemannSymmetries sheetRiemann := by
  constructor
  · intro a b c e
    simp only [sheetRiemann]
    rw [sheetWedge_skew 2 a b, sheetWedge_skew 3 a b]
    ring
  · intro a b c e
    simp only [sheetRiemann]
    ring

open FromAxioms.Horizon in
theorem sheet_tidal : tidal sheetRiemann = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tidal, sheetRiemann, sheetWedge, ray, quad_vec]

/-- The model ray: `J = cos x`, `V = -sin x`, and entropy flux `x / (2Gℏ)`. -/
noncomputable def sheetBeam (G ℏ : ℝ) : Beam where
  J x := Real.cos x • (1 : Screen)
  V x := (-Real.sin x) • (1 : Screen)
  R _ := sheetRiemann
  T _ := (8 * π * G)⁻¹ • contraction sheetRiemann
  s x := x / (2 * (G * ℏ))
  ds _ := 1 / (2 * (G * ℏ))

open FromAxioms.Horizon in
theorem sheet_energy (G ℏ x : ℝ) : (sheetBeam G ℏ).energy x = (8 * π * G)⁻¹ * 2 := by
  change quad ((8 * π * G)⁻¹ • contraction sheetRiemann) ray = _
  have h : ∀ (c : ℝ) (S : Form) (k : Fin 4 → ℝ), quad (c • S) k = c * quad S k := by
    intro c S k
    simp [quad, Matrix.smul_mulVec, dotProduct_smul]
  rw [h, ← screen_trace sheet_symmetries, sheet_tidal]
  simp

theorem sheet_area (G ℏ x : ℝ) : (sheetBeam G ℏ).area x = Real.cos x ^ 2 := by
  simp [Beam.area, sheetBeam]

theorem sheet_expansion_zero (G ℏ : ℝ) :
    expansion (sheetBeam G ℏ).J (sheetBeam G ℏ).V 0 = 0 := by
  simp [expansion, deformation, sheetBeam]

open FromAxioms.Horizon in
/-- The model ray evolves as required on any affine length up to one. -/
theorem sheet_evolution (hG : 0 < G) (hh : 0 < ℏ) {L : ℝ} (hL0 : 0 ≤ L) (hL : L ≤ 1) :
    (sheetBeam G ℏ).Evolution G ℏ L := by
  have hπ : (8 * π * G) ≠ 0 := by positivity
  refine ⟨hL0, fun _ _ => sheet_symmetries, fun _ _ => ⟨0, ?_⟩, fun x _ => ⟨?_, ?_⟩,
    fun x hx => ?_, ?_, ?_, fun x _ => ?_, fun x _ => ?_⟩
  · change contraction sheetRiemann - (8 * π * G) • ((8 * π * G)⁻¹ • contraction sheetRiemann)
      = (0 : ℝ) • eta
    rw [smul_smul, mul_inv_cancel₀ hπ, one_smul, sub_self, zero_smul]
  · change HasDerivAt (fun x => Real.cos x • (1 : Screen)) ((-Real.sin x) • (1 : Screen)) x
    rw [hasDerivAt_matrix_iff]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (Real.hasDerivAt_cos x).mul_const _
  · change HasDerivAt (fun x => (-Real.sin x) • (1 : Screen))
      (-(tidal sheetRiemann * (Real.cos x • (1 : Screen)))) x
    rw [sheet_tidal, one_mul, ← neg_smul, hasDerivAt_matrix_iff]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (Real.hasDerivAt_sin x).neg.mul_const _
  · rw [sheet_area]
    have : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
    positivity
  · simp [deformation, sheetBeam, Matrix.IsSymm]
  · exact continuousOn_id.div_const _
  · exact (hasDerivAt_id x).div_const _
  · change 1 / (2 * (G * ℏ)) ≤ 2 * π / ℏ * (sheetBeam G ℏ).energy x
    rw [sheet_energy]
    apply le_of_eq
    field_simp
    ring

/-- The model ray carries positive entropy over unit length. -/
theorem sheet_entropy_pos (hG : 0 < G) (hh : 0 < ℏ) : 0 < (sheetBeam G ℏ).entropy 1 := by
  unfold Beam.entropy
  simp only [sheet_area]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ one_pos
  · exact (by fun_prop : Continuous fun x => (sheetBeam G ℏ).s x * Real.cos x ^ 2)
      |>.intervalIntegrable _ _
  · intro x hx
    have : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
    have hs : 0 < (sheetBeam G ℏ).s x := by
      change 0 < x / (2 * (G * ℏ))
      exact div_pos hx.1 (by positivity)
    positivity

/-- One model ray of unit length with transverse weight `c`. It is a `Crossing` with
initial area `c` for any record whose entropy is at most `c` times the ray's entropy. -/
noncomputable def modelCrossing (hG : 0 < G) (hh : 0 < ℏ) {W : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : recordEntropy W ≤ c * (sheetBeam G ℏ).entropy 1) : Crossing G ℏ c W where
  X := Unit
  μ := c.toNNReal • Measure.dirac ()
  B _ := sheetBeam G ℏ
  L _ := 1
  rays := ae_of_all _ fun _ => ⟨sheet_evolution hG hh zero_le_one le_rfl, one_pos,
    by simp [sheetBeam], (sheet_expansion_zero G ℏ).le⟩
  hs := integrable_const _
  ha := integrable_const _
  hb := integrable_const _
  area := by
    rw [integral_smul_nnreal_measure, integral_dirac, sheet_area, Real.cos_zero, NNReal.smul_def,
      Real.coe_toNNReal _ hc]
    simp
  through := by
    rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, Real.coe_toNNReal _ hc,
      smul_eq_mul]
    exact h

/-- **Crossings exist for every number of messages.** -/
theorem crossing_exists (hG : 0 < G) (hh : 0 < ℏ) {W : ℕ} (hW : 0 < W) :
    ∃ A, 0 < A ∧ Nonempty (Crossing G ℏ A W) := by
  have he := sheet_entropy_pos hG hh
  have hl : 0 ≤ Real.log W := Real.log_nonneg (by exact_mod_cast hW)
  refine ⟨(Real.log W + 1) / (sheetBeam G ℏ).entropy 1, by positivity,
    ⟨modelCrossing hG hh (by positivity) ?_⟩⟩
  rw [record_entropy hW, div_mul_cancel₀ _ he.ne']
  linarith

/-! ## A thermodynamic route independent of light sheets

Let s(m) be the net entropy removed from the exterior as the hole grows to
mass m. The local cost rule is T(m) s'(m) ≤ 1. Reversible transfer gives
equality. This is a differential second-law hypothesis in energy units.
It is Bekenstein's generalized second law: the horizon entropy gained covers the
entropy lost outside. We require continuity down to mass zero, but never evaluate the temperature
there. Extending the semiclassical law to arbitrarily small positive masses
is an idealization.
-/

/-- Temperature read from the imaginary-time period at the Schwarzschild radius. -/
noncomputable def hawking (G ℏ m : ℝ) : ℝ :=
  Unruh.kmsTemperature ℏ 1 (2 * π / Unruh.surfaceGravity 1 (2 * G * m))

theorem hawking_eq (hG : 0 < G) (hm : 0 < m) :
    hawking G ℏ m = Scales.temperature G ℏ 1 1 m := by
  simpa [hawking] using Unruh.hawking_temperature G ℏ 1 1 m hG one_pos one_pos hm

theorem hawking_pos (hG : 0 < G) (hh : 0 < ℏ) (hm : 0 < m) : 0 < hawking G ℏ m := by
  rw [hawking_eq hG hm]
  unfold Scales.temperature
  positivity

/-- A history of the entropy transferred, parametrized by mass. -/
structure Transfer (M : ℝ) where
  entropy : ℝ → ℝ
  continuous : ContinuousOn entropy (Icc 0 M)
  smooth : ∀ m ∈ Ioo 0 M, DifferentiableAt ℝ entropy m

variable {M : ℝ}

/-- Net transfer is insensitive to an additive constant in the entropy. -/
noncomputable def Transfer.net (p : Transfer M) := p.entropy M - p.entropy 0

/-- The heat required per unit increase of mass. -/
noncomputable def Transfer.cost (p : Transfer M) (G ℏ m : ℝ) :=
  hawking G ℏ m * deriv p.entropy m

/-- Compare two histories by a pointwise comparison of their heat costs. -/
theorem net_le_of_cost_le (hG : 0 < G) (hh : 0 < ℏ) (hM : 0 ≤ M)
    (p q : Transfer M) (h : ∀ m ∈ Ioo 0 M, p.cost G ℏ m ≤ q.cost G ℏ m) :
    p.net ≤ q.net := by
  have hm : MonotoneOn (fun x => q.entropy x - p.entropy x) (Icc 0 M) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 M) (q.continuous.sub p.continuous)
    · rw [interior_Icc]
      exact fun m hm =>
        ((q.smooth m hm).sub (p.smooth m hm)).differentiableWithinAt
    · rw [interior_Icc]
      intro m hm
      rw [((q.smooth m hm).hasDerivAt.sub (p.smooth m hm).hasDerivAt).deriv]
      exact sub_nonneg.mpr (le_of_mul_le_mul_left (h m hm) (hawking_pos hG hh hm.1))
  have hends := hm (left_mem_Icc.mpr hM) (right_mem_Icc.mpr hM) hM
  unfold Transfer.net
  linarith

/-- A comparison function, `4 π G m ^ 2 / ℏ`. No physical process is assumed to have this
entropy or even to be reversible. The two facts used about it below are computed here, not
taken from the box on a quarter of the area, so this route does not rest on that box. -/
noncomputable def reference (G ℏ M : ℝ) : Transfer M where
  entropy := Scales.entropy G ℏ 1 1
  continuous := by unfold Scales.entropy; fun_prop
  smooth := by intros; unfold Scales.entropy; fun_prop

/-- The comparison entropy `4 π G m ^ 2 / ℏ` changes at the rate `8 π G m / ℏ`. -/
theorem reference_deriv (G ℏ m : ℝ) :
    HasDerivAt (Scales.entropy G ℏ 1 1) (8 * π * G * m / ℏ) m := by
  have h := ((hasDerivAt_pow 2 m).const_mul (4 * π * G)).div_const ℏ
  have hf : Scales.entropy G ℏ 1 1 = fun x => 4 * π * G * x ^ 2 / ℏ := by
    funext x
    simp only [Scales.entropy]
    ring
  rw [hf]
  refine h.congr_deriv ?_
  push_cast
  ring

theorem reference_cost (hG : 0 < G) (hh : 0 < ℏ) (hm : 0 < m) :
    (reference G ℏ M).cost G ℏ m = 1 := by
  unfold Transfer.cost
  change hawking G ℏ m * deriv (Scales.entropy G ℏ 1 1) m = 1
  rw [hawking_eq hG hm, (reference_deriv G ℏ m).deriv]
  unfold Scales.temperature
  field_simp

theorem reference_net (hG : 0 < G) (hh : 0 < ℏ) :
    (reference G ℏ M).net = Scales.area G 1 M / (4 * (G * ℏ)) := by
  change Scales.entropy G ℏ 1 1 M - Scales.entropy G ℏ 1 1 0 = _
  unfold Scales.entropy Scales.area
  field_simp
  ring

/-- Integrating the local cost gives the quarter without assuming an area ansatz. -/
theorem entropy_from_cost (hG : 0 < G) (hh : 0 < ℏ) (hM : 0 ≤ M)
    (p : Transfer M) (cost : ∀ m ∈ Ioo 0 M, p.cost G ℏ m ≤ 1) :
    p.net ≤ Scales.area G 1 M / (4 * (G * ℏ)) := by
  rw [← reference_net hG hh]
  exact net_le_of_cost_le hG hh hM p _ fun m hm =>
    (cost m hm).trans_eq (reference_cost hG hh hm.1).symm

/-- Equality in the local heat law pins down the entropy difference exactly. -/
theorem entropy_from_reversibility (hG : 0 < G) (hh : 0 < ℏ) (hM : 0 ≤ M)
    (p : Transfer M) (rev : ∀ m ∈ Ioo 0 M, p.cost G ℏ m = 1) :
    p.net = Scales.area G 1 M / (4 * (G * ℏ)) := by
  refine le_antisymm (entropy_from_cost hG hh hM p fun m hm => (rev m hm).le) ?_
  rw [← reference_net hG hh]
  exact net_le_of_cost_le hG hh hM _ p fun m hm =>
    (reference_cost hG hh hm.1).le.trans_eq (rev m hm).symm

/-! ## Operational capacity of a region -/

/-- Experiments available in a region. The two predicates are independent.
The first describes perfectly readable messages, the second the physically
available transfers to a hole of final mass M. -/
structure Region where
  reads : ℕ → Prop
  one : reads 1
  available : ∀ M : ℝ, Transfer M → Prop

/-- For each readable size we can transfer the entropy of an equal mixture
without leaving that entropy outside or producing a larger horizon. -/
def Capturable (R : Region) (G A : ℝ) : Prop :=
  ∀ W, R.reads W → 0 < W → ∃ (M : ℝ) (p : Transfer M),
    R.available M p ∧ 0 ≤ M ∧ Scales.area G 1 M ≤ A ∧ recordEntropy W ≤ p.net

/-- The differential second law concerns only the allowed transfers. It
mentions neither surface area nor the number of distinguishable states.

By the first law `T dS_BH = dm`, the condition `T ds/dm ≤ 1` says `ds ≤ dS_BH`: the
entropy lost outside is at most the entropy the horizon gains. This is Bekenstein's
generalized second law in differential form, applied along each allowed transfer. -/
def HeatLaw (R : Region) (G ℏ : ℝ) : Prop :=
  ∀ M (p : Transfer M), R.available M p → ∀ m ∈ Ioo 0 M, p.cost G ℏ m ≤ 1

variable {R : Region}

/-- The bound holds for every finite code, even before knowing that the region
has a largest one. The capturing process may depend on the code size. -/
theorem count_from_capture (hG : 0 < G) (hh : 0 < ℏ) (cap : Capturable R G A)
    (law : HeatLaw R G ℏ) (W : ℕ) (read : R.reads W) :
    (W : ℝ) ≤ exp (A / (4 * (G * ℏ))) := by
  rcases W.eq_zero_or_pos with rfl | hW
  · simpa using (exp_pos (A / (4 * (G * ℏ)))).le
  obtain ⟨M, p, hp, hM, ha, hs⟩ := cap W read hW
  apply count_of_entropy_le
  exact hs.trans ((entropy_from_cost hG hh hM p (law M p hp)).trans
    (div_le_div_of_nonneg_right ha (by positivity)))

/-- **Area-limited information under capture and the heat law.** -/
theorem area_capacity (hG : 0 < G) (hh : 0 < ℏ) (cap : Capturable R G A)
    (law : HeatLaw R G ℏ) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ exp (A / (4 * (G * ℏ))) :=
  finite_capacity R.one (count_from_capture hG hh cap law)

/-- A region qualifies if each nonempty experiment admits a light sheet,
or if the whole region allows capture subject to the local heat cost.
`Region` has no surface. In both routes `A` is a number that the hypotheses tie to an
area: the initial area of the light sheet, or the largest horizon area of the capture.
That it is the area of the region's boundary is not stated here. -/
def Admissible (R : Region) (G ℏ A : ℝ) : Prop :=
  (∀ W, R.reads W → 0 < W → Nonempty (Crossing G ℏ A W)) ∨
    (Capturable R G A ∧ HeatLaw R G ℏ)

/-- **H.** Every qualifying region has finite capacity. Neither a preferred
shape of the surface nor a finite dimension of the region is required. -/
theorem area_limited_information (hG : 0 < G) (hh : 0 < ℏ) (h : Admissible R G ℏ A) :
    ∃ N : ℕ, IsGreatest {W | R.reads W} N ∧ (N : ℝ) ≤ exp (A / (4 * (G * ℏ))) := by
  rcases h with sheet | ⟨cap, law⟩
  · refine finite_capacity R.one fun W hw => ?_
    rcases W.eq_zero_or_pos with rfl | hW
    · simpa using (exp_pos _).le
    obtain ⟨c⟩ := sheet W hw hW
    exact count_from_light_sheet hG hh c
  · exact area_capacity hG hh cap law

/-- In bits, the bound applies to every jointly readable binary string. -/
theorem readable_bits (hG : 0 < G) (hh : 0 < ℏ) (h : Admissible R G ℏ A)
    {b : ℕ} (read : R.reads (2 ^ b)) :
    (b : ℝ) * log 2 ≤ A / (4 * (G * ℏ)) := by
  obtain ⟨N, hN, bound⟩ := area_limited_information hG hh h
  have le : (2 : ℕ) ^ b ≤ N := hN.2 read
  have hb : (2 : ℝ) ^ b ≤ N := by exact_mod_cast le
  simpa only [log_pow] using (log_le_iff_le_exp (by positivity)).mpr (hb.trans bound)

/-- A spatial ball with at least ρ readable bits per unit volume eventually
violates the proposed count. This is an obstruction to applying H to all
interiors. Realizing the density is a separate physical question. -/
theorem large_ball_obstruction (hG : 0 < G) (hh : 0 < ℏ) {ρ r : ℝ}
    (hρ : 0 < ρ) (large : 3 / (4 * G * ℏ * ρ * log 2) < r)
    {b : ℕ} (density : ρ * (4 / 3 * π * r ^ 3) ≤ (b : ℝ)) :
    exp (4 * π * r ^ 2 / (4 * (G * ℏ))) < (2 : ℝ) ^ b := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hr : 0 < r := lt_trans (by positivity) large
  have h := (div_lt_iff₀ (by positivity)).mp large
  rw [← log_lt_log_iff (exp_pos _) (by positivity), log_exp, log_pow]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right density hl.le)
  field_simp
  linarith

theorem no_uniform_bit_density (hG : 0 < G) (hh : 0 < ℏ) (ball : ℝ → Region)
    (all : ∀ r, 0 < r → Admissible (ball r) G ℏ (4 * π * r ^ 2))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ¬ ∀ r, 0 < r → ∃ b : ℕ, (ball r).reads (2 ^ b) ∧
      ρ * (4 / 3 * π * r ^ 3) ≤ (b : ℝ) := by
  intro dense
  have hl : 0 < log 2 := log_pos (by norm_num)
  let r := 3 / (4 * G * ℏ * ρ * log 2) + 1
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨b, read, hd⟩ := dense r hr
  have h := large_ball_obstruction hG hh hρ (r := r) (lt_add_one _) hd
  rw [← log_lt_log_iff (exp_pos _) (by positivity), log_exp, log_pow] at h
  exact h.not_ge (readable_bits hG hh (all r hr) read)

/-- If at most ε nats of the reversible entropy are missing from the
readable ensemble, we get a lower count even at nonintegral values of
the exponential. This direction uses no assumption of equal weights. -/
theorem horizon_lower_count (hG : 0 < G) (hh : 0 < ℏ) (hM : 0 ≤ M)
    (area : Scales.area G 1 M = A) (p : Transfer M)
    (rev : ∀ m ∈ Ioo 0 M, p.cost G ℏ m = 1)
    {W : ℕ} (q : Fin W → ℝ) (hq : ∀ i, 0 ≤ q i) (norm : ∑ i, q i = 1)
    {ε : ℝ} (loss : p.net - ε ≤ Shannon.shannon 1 q) :
    exp (A / (4 * (G * ℏ)) - ε) ≤ (W : ℝ) := by
  have hw : 0 < W := by
    by_contra! h
    have : W = 0 := Nat.eq_zero_of_le_zero h
    subst W
    simp at norm
  have hu := loss.trans (Shannon.shannon_le_log 1 q one_pos hq norm)
  rw [entropy_from_reversibility hG hh hM p rev, area, Fintype.card_fin, one_mul] at hu
  exact (le_log_iff_exp_le (by exact_mod_cast hw)).mp hu

/-- **Horizon saturation.** Suppose a readable ensemble at the limiting
horizon accounts for the net entropy of a reversible process. Its weights
are arbitrary in the hypotheses. Shannon's inequality gives the reverse
count bound. Together the two bounds force saturation and uniform weights. -/
theorem horizon_saturation (hG : 0 < G) (hh : 0 < ℏ) (h : Admissible R G ℏ A)
    (hM : 0 ≤ M) (area : Scales.area G 1 M = A)
    {W : ℕ} (read : R.reads W) (q : Fin W → ℝ)
    (hq : ∀ i, 0 ≤ q i) (norm : ∑ i, q i = 1)
    (realized : ∃ p : Transfer M, R.available M p ∧
      (∀ m ∈ Ioo 0 M, p.cost G ℏ m = 1) ∧ p.net = Shannon.shannon 1 q) :
    IsGreatest {n | R.reads n} W ∧ (W : ℝ) = exp (A / (4 * (G * ℏ))) ∧
      ∀ i, q i = 1 / (W : ℝ) := by
  obtain ⟨p, _, rev, net⟩ := realized
  have hs := entropy_from_reversibility hG hh hM p rev
  rw [net, area] at hs
  have lower := horizon_lower_count hG hh hM area p rev q hq norm (ε := 0)
    (by rw [sub_zero, net])
  rw [sub_zero] at lower
  obtain ⟨N, hN, bound⟩ := area_limited_information hG hh h
  have upper : (W : ℝ) ≤ N := by exact_mod_cast (show W ≤ N from hN.2 read)
  have he := (upper.trans bound).antisymm lower
  refine ⟨⟨read, fun n hn => ?_⟩, he, ?_⟩
  · have hn' : (N : ℝ) ≤ W := bound.trans_eq he.symm
    exact (show n ≤ N from hN.2 hn).trans (by exact_mod_cast hn')
  · have eq := Shannon.shannon_eq_log_iff 1 q one_pos hq norm
    rw [Fintype.card_fin, one_mul] at eq
    apply eq.mp
    rw [hs, he, log_exp]

/-! ## Sharpness and its limits -/

/-- The classical mass parameter giving a prescribed nonnegative entropy.
This inversion is arithmetic, without any assumption about microstates. -/
theorem mass_for_entropy (hG : 0 < G) (hh : 0 < ℏ) {s : ℝ} (hs : 0 ≤ s) :
    ∃ M : ℝ, 0 ≤ M ∧ Scales.area G 1 M / (4 * (G * ℏ)) = s := by
  refine ⟨√(s * ℏ / (4 * π * G)), sqrt_nonneg _, ?_⟩
  rw [Scales.area, sq_sqrt (by positivity)]
  field_simp
  ring

/-- A finite register with the comparison curve as its one allowed transfer
at each mass. This is a consistency check on the hypotheses, not a model
of the microscopic dynamics of a black hole. -/
def register (G ℏ : ℝ) (N : ℕ) (hn : 1 ≤ N) : Region where
  reads W := W ≤ N
  one := hn
  available M p := p = reference G ℏ M

/-- Every positive integer below the exponential is possible in the abstract
model. Thus the bound cannot be improved on the stated assumptions. -/
theorem sharp_capacity (hG : 0 < G) (hh : 0 < ℏ) (N : ℕ) (hn : 1 ≤ N)
    (fits : (N : ℝ) ≤ exp (A / (4 * (G * ℏ)))) :
    ∃ R : Region, Capturable R G A ∧ HeatLaw R G ℏ ∧ IsGreatest {W | R.reads W} N := by
  refine ⟨register G ℏ N hn, ?_, ?_, show N ≤ N from le_rfl, fun _ h => h⟩
  · intro W read hw
    have hW : 1 ≤ (W : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hw
    obtain ⟨M, hm, ha⟩ := mass_for_entropy hG hh (log_nonneg hW)
    refine ⟨M, reference G ℏ M, rfl, hm, ?_, ?_⟩
    · have hle : (W : ℝ) ≤ N := by exact_mod_cast (show W ≤ N from read)
      have h := (log_le_iff_le_exp (by linarith : 0 < (W : ℝ))).mpr (hle.trans fits)
      rw [← ha] at h
      exact (div_le_div_iff_of_pos_right (by positivity : 0 < 4 * (G * ℏ))).mp h
    · rw [record_entropy hw, reference_net hG hh, ha]
  · intro M p hp m hm
    change p = reference G ℏ M at hp
    rw [hp, reference_cost hG hh hm.1]

/-- **The light-sheet route of H is not vacuous.** The finite register that reads at most
`N` messages, for example `N = 2`, meets the first condition of `Admissible`: every record
it can read crosses a model light sheet of one common initial area. -/
theorem sheet_route_nonvacuous (hG : 0 < G) (hh : 0 < ℏ) (N : ℕ) (hn : 1 ≤ N) :
    ∃ A, 0 < A ∧ ∀ W, (register G ℏ N hn).reads W → 0 < W → Nonempty (Crossing G ℏ A W) := by
  have he := sheet_entropy_pos hG hh
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hn
  have hl : 0 ≤ Real.log N := Real.log_nonneg hN
  refine ⟨(Real.log N + 1) / (sheetBeam G ℏ).entropy 1, by positivity, fun W hw hW =>
    ⟨modelCrossing hG hh (by positivity) ?_⟩⟩
  have hw' : (W : ℝ) ≤ N := by exact_mod_cast (show W ≤ N from hw)
  have hlog := Real.log_le_log (by exact_mod_cast hW) hw'
  rw [record_entropy hW, div_mul_cancel₀ _ he.ne']
  linarith

/-- For any area, rounding down gives the exact largest count compatible
with the two assumptions across all regions in the model. -/
theorem optimal_count (hG : 0 < G) (hh : 0 < ℏ) (ha : 0 ≤ A) :
    IsGreatest {N : ℕ | ∃ R : Region, Capturable R G A ∧ HeatLaw R G ℏ ∧ R.reads N}
      ⌊exp (A / (4 * (G * ℏ)))⌋₊ := by
  have he : 1 ≤ exp (A / (4 * (G * ℏ))) := one_le_exp (by positivity)
  have hn : 1 ≤ ⌊exp (A / (4 * (G * ℏ)))⌋₊ := Nat.le_floor (by simpa using he)
  obtain ⟨r, cap, law, h⟩ := sharp_capacity hG hh _ hn (Nat.floor_le (exp_pos _).le)
  refine ⟨⟨r, cap, law, h.1⟩, ?_⟩
  rintro n ⟨r', cap', law', read⟩
  exact Nat.le_floor (count_from_capture hG hh cap' law' n read)

/-- The best integer count loses less than one over that count in nats.
This describes rounding alone. Physical deficits need a separate estimate. -/
theorem rounding_deficit {s : ℝ} (hs : 0 ≤ s) :
    let N : ℝ := ⌊exp s⌋₊
    0 ≤ s - log N ∧ s - log N < 1 / N := by
  let N : ℝ := ⌊exp s⌋₊
  have he : 1 ≤ exp s := one_le_exp hs
  have hn : 1 ≤ ⌊exp s⌋₊ := Nat.le_floor (by simpa using he)
  have hn' : 1 ≤ N := by unfold N; exact_mod_cast hn
  have hp : 0 < N := zero_lt_one.trans_le hn'
  have hu : exp s < N + 1 := Nat.lt_floor_add_one _
  have hle : N ≤ exp s := Nat.floor_le (exp_pos _).le
  refine ⟨sub_nonneg.mpr ((log_le_iff_le_exp hp).mpr hle), ?_⟩
  change s - log N < 1 / N
  rw [← log_exp s, ← log_div (exp_pos s).ne' hp.ne']
  exact (log_le_sub_one_of_pos (div_pos (exp_pos s) hp)).trans_lt (by field_simp; linarith)

/-- If every positive real mass is allowed, literal equality at *every*
horizon is impossible. The exponential can fall halfway between successive
integers, even when both are arbitrarily large. -/
theorem saturation_gap (hG : 0 < G) (hh : 0 < ℏ) (n : ℕ) (hn : 1 ≤ n) :
    ∃ M : ℝ, 0 < M ∧
      exp (Scales.area G 1 M / (4 * (G * ℏ))) = (n : ℝ) + 1 / 2 ∧
      ∀ W : ℕ, (W : ℝ) ≠ exp (Scales.area G 1 M / (4 * (G * ℏ))) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 < (n : ℝ) + 1 / 2 := by linarith
  obtain ⟨M, hm, ha⟩ := mass_for_entropy hG hh (log_pos hx).le
  have hp : 0 < M := hm.lt_of_ne (by
    rintro rfl
    simp [Scales.area] at ha
    rw [one_div] at hx
    exact (log_pos hx).ne ha)
  refine ⟨M, hp, ?_, ?_⟩
  · rw [ha, exp_log (by linarith)]
  intro W
  rw [ha, exp_log (by linarith)]
  rcases le_or_gt W n with h | h
  · have : (W : ℝ) ≤ n := by exact_mod_cast h
    linarith
  · have : (n : ℝ) + 1 ≤ W := by exact_mod_cast Nat.succ_le_of_lt h
    linarith

end FromAxioms.AreaCapacity
