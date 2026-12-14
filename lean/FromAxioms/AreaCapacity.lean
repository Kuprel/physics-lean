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
equiprobable, regardless of the dimension of the system carrying them. -/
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
entropy gradient, Einstein equation and deviation law remain inputs. -/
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

/-! ## A thermodynamic route independent of light sheets

Let s(m) be the net entropy removed from the exterior as the hole grows to
mass m. The local cost rule is T(m) s'(m) ≤ 1. Reversible transfer gives
equality. This is a differential second-law hypothesis in energy units.
We require continuity down to mass zero, but never evaluate the temperature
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

/-- A comparison function, computed from the first law. No physical
process is assumed to have this entropy or even to be reversible. -/
noncomputable def reference (G ℏ M : ℝ) : Transfer M where
  entropy := Scales.entropy G ℏ 1 1
  continuous := by unfold Scales.entropy; fun_prop
  smooth := by intros; unfold Scales.entropy; fun_prop

theorem reference_cost (hG : 0 < G) (hh : 0 < ℏ) (hm : 0 < m) :
    (reference G ℏ M).cost G ℏ m = 1 := by
  have ht := hawking_pos hG hh hm
  rw [hawking_eq hG hm] at ht
  unfold Transfer.cost
  change hawking G ℏ m * deriv (Scales.entropy G ℏ 1 1) m = 1
  rw [hawking_eq hG hm, (Scales.first_law G ℏ 1 1 hG hh one_pos one_pos m hm).deriv,
    one_pow, mul_one_div_cancel ht.ne']

theorem reference_net (hG : 0 < G) (hh : 0 < ℏ) :
    (reference G ℏ M).net = Scales.area G 1 M / (4 * (G * ℏ)) := by
  have hz : Scales.entropy G ℏ 1 1 0 = 0 := by simp [Scales.entropy]
  change Scales.entropy G ℏ 1 1 M - Scales.entropy G ℏ 1 1 0 = _
  rw [hz, sub_zero, Scales.entropy_eq_area_law G ℏ 1 1 M hG hh one_pos]
  simp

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
mentions neither surface area nor the number of distinguishable states. -/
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
or if the whole region allows capture subject to the local heat cost. -/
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
