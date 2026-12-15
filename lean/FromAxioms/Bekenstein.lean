import FromAxioms.LightSheets

/-!
# From the area difference to the width bound

For an initially parallel, twist-free family the true area A satisfies

    A'' = (θ²/2 - tr(σ²) - 8πG T(k,k)) A.

Thus if the total focusing term tr(σ²) + 8πG T(k,k) lies between zero and
8πG p, and A starts at one, the area loss is at most 8πG times the first
moment of p about the final cut. Apply the light sheet bound twice, with opposite
orientations. The two weights add to the width of the slab.

For shear-free beams with the null energy condition, p can be the null energy
density itself. For other beams the budget must also cover shear. The measured
entropies of the two sheets and the reversed energy profiles are physical inputs.
This is a sufficient-condition version of the argument in hep-th/0210295.

`model_slab` shows that the hypotheses can hold with positive entropy: a model beam
meets `Slab`, and so `Conditions`, in both directions.
-/

namespace FromAxioms.Bekenstein

open Set MeasureTheory Filter Topology Real Matrix
open FromAxioms.Raychaudhuri FromAxioms.Holography FromAxioms.LightSheets

noncomputable def theta (B : Beam) := expansion B.J B.V

noncomputable def focusingTerm (B : Beam) (G x : ℝ) : ℝ :=
  let σ := shear (deformation B.J B.V x)
  (σ * σ).trace + 8 * π * G * B.energy x

/-- Per unit initial transverse area. Only the initial expansion needs to vanish. -/
structure Slab (B : Beam) (G ℏ L : ℝ) (p : ℝ → ℝ) : Prop extends B.Conditions G ℏ L where
  unitArea : B.area 0 = 1
  parallel : theta B 0 = 0
  continuous : ContinuousOn p (Icc 0 L)
  budget : ∀ x ∈ Ioo 0 L, 0 ≤ focusingTerm B G x ∧ focusingTerm B G x ≤ 8 * π * G * p x

variable {B C : Beam} {G ℏ L : ℝ} {p : ℝ → ℝ}

/-- With zero shear there is no gravitational contribution to the budget. -/
theorem shear_free (hG : 0 < G) (H : B.Conditions G ℏ L) (ha : B.area 0 = 1)
    (ht : theta B 0 = 0) (hc : ContinuousOn B.energy (Icc 0 L))
    (he : ∀ x ∈ Ioo 0 L, 0 ≤ B.energy x)
    (hs : ∀ x ∈ Ioo 0 L, shear (deformation B.J B.V x) = 0) :
    Slab B G ℏ L B.energy := by
  refine ⟨H, ha, ht, hc, ?_⟩
  intro x hx
  simp only [focusingTerm, hs x hx, Matrix.mul_zero, Matrix.trace_zero, zero_add]
  exact ⟨mul_nonneg (by positivity) (he x hx), le_rfl⟩

theorem Slab.theta_deriv (H : Slab B G ℏ L p) (x : ℝ) (hx : x ∈ Ico 0 L) :
    HasDerivAt (theta B) (-(theta B x ^ 2 / 2) - focusingTerm B G x) x := by
  have hc : Icc (0 : ℝ) x ⊆ Icc 0 L := Icc_subset_Icc_right hx.2.le
  have hd : ∀ y ∈ Icc 0 x, (B.J y).det ≠ 0 :=
    fun y hy => (H.regular y ⟨hy.1, hy.2.trans_lt hx.2⟩).ne'
  have hsym := twist_free_stays_twist_free B.J B.V B.K x
    (fun y hy => H.deviation y (hc hy)) hd (fun y hy => H.symm y (hc hy))
    H.twistFree x (right_mem_Icc.mpr hx.1)
  have h := raychaudhuri_two B.J B.V B.K x (H.deviation x (Ico_subset_Icc_self hx))
    (H.regular x hx).ne'
  rw [twist_eq_zero_of_symm _ hsym, Matrix.mul_zero, Matrix.trace_zero, sub_zero,
    H.trace x (Ico_subset_Icc_self hx), sub_sub] at h
  exact h

theorem Slab.area_deriv (H : Slab B G ℏ L p) (x : ℝ) (hx : x ∈ Ico 0 L) :
    HasDerivAt B.area (theta B x * B.area x) x :=
  area_rate _ _ _ (H.deviation x (Ico_subset_Icc_self hx)).velocity (H.regular x hx).ne'

/-- Initially parallel rays cannot start expanding under nonnegative focusing. -/
theorem Slab.nonexpanding (H : Slab B G ℏ L p) (x : ℝ) (hx : x ∈ Ico 0 L) :
    theta B x ≤ 0 ∧ B.area x ≤ 1 := by
  have hc : Icc (0 : ℝ) x ⊆ Ico 0 L := fun _ hy => ⟨hy.1, hy.2.trans_lt hx.2⟩
  have hm : AntitoneOn (theta B) (Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (fun y hy => (H.theta_deriv y (hc hy)).continuousAt.continuousWithinAt)
    · rw [interior_Icc]
      exact fun y hy =>
        (H.theta_deriv y (hc (Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy' := hc (Ioo_subset_Icc_self hy)
      rw [(H.theta_deriv y hy').deriv]
      exact sub_nonpos.mpr ((neg_nonpos.mpr (by positivity)).trans
        (H.budget y ⟨hy.1, hy'.2⟩).1)
  have h0 := left_mem_Icc.mpr hx.1
  have h1 := right_mem_Icc.mpr hx.1
  have hn : ∀ y ∈ Icc 0 x, theta B y ≤ 0 := fun y hy =>
    (hm h0 hy hy.1).trans_eq H.parallel
  have ha : AntitoneOn B.area (Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
      (H.area_continuous.mono (Icc_subset_Icc_right hx.2.le))
    · rw [interior_Icc]
      exact fun y hy =>
        (H.area_deriv y (hc (Ioo_subset_Icc_self hy))).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro y hy
      have hy' := Ioo_subset_Icc_self hy
      rw [(H.area_deriv y (hc hy')).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (hn y hy') (H.regular _ (hc hy')).le
  exact ⟨hn x h1, (ha h0 h1 hx.1).trans_eq H.unitArea⟩

/-- The second derivative of the area, including the favorable expansion term. -/
theorem Slab.area_second (H : Slab B G ℏ L p) (x : ℝ) (hx : x ∈ Ico 0 L) :
    HasDerivAt (fun t => theta B t * B.area t)
      ((theta B x ^ 2 / 2 - focusingTerm B G x) * B.area x) x := by
  exact ((H.theta_deriv x hx).fun_mul (H.area_deriv x hx)).congr_deriv (by ring)

/-- The auxiliary function -A(x) - (t-x)A'(x) cancels the first derivative. -/
theorem Slab.loss_before (H : Slab B G ℏ L p) (t : ℝ) (ht : t ∈ Ico 0 L) :
    1 - B.area t ≤ ∫ x in 0..t, 8 * π * G * ((L - x) * p x) := by
  let F := fun x => -B.area x - (t - x) * (theta B x * B.area x)
  let D := fun x => (t - x) * ((focusingTerm B G x - theta B x ^ 2 / 2) * B.area x)
  have hc : Icc (0 : ℝ) t ⊆ Ico 0 L := fun _ hy => ⟨hy.1, hy.2.trans_lt ht.2⟩
  have hd : ∀ x ∈ Icc 0 t, HasDerivAt F (D x) x := by
    intro x hx
    have h := (H.area_deriv x (hc hx)).neg.fun_sub
      (((hasDerivAt_id' x).const_sub t).fun_mul (H.area_second x (hc hx)))
    exact h.congr_deriv (by unfold D; ring)
  have hb : ∀ x ∈ Ioo 0 t, D x ≤ 8 * π * G * ((L - x) * p x) := by
    intro x hx
    have hx' := hc (Ioo_subset_Icc_self hx)
    obtain ⟨hn, hp⟩ := H.budget x ⟨hx.1, hx'.2⟩
    have hA := (H.nonexpanding x hx').2
    have he : (focusingTerm B G x - theta B x ^ 2 / 2) * B.area x ≤ focusingTerm B G x :=
      (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (H.regular x hx').le).trans
        (mul_le_of_le_one_right hn hA)
    calc D x ≤ (t - x) * focusingTerm B G x :=
          mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hx.2.le)
      _ ≤ (L - x) * (8 * π * G * p x) :=
          mul_le_mul (sub_le_sub_right ht.2.le x) hp hn (sub_nonneg.mpr hx'.2.le)
      _ = 8 * π * G * ((L - x) * p x) := by ring
  have hp : ContinuousOn (fun x => 8 * π * G * ((L - x) * p x)) (Icc 0 t) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul
      (H.continuous.mono (Icc_subset_Icc_right ht.2.le)))
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le ht.1
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    hp.integrableOn_Icc hb
  simpa [F, H.unitArea, H.parallel, sub_eq_add_neg, add_comm] using h

/-- The focusing bound remains valid if the last cut contains a caustic. -/
theorem Slab.loss (H : Slab B G ℏ L p) :
    1 - B.area L ≤ 8 * π * G * ∫ x in 0..L, (L - x) * p x := by
  rcases H.length.eq_or_lt with h | h
  · subst L
    simp [H.unitArea]
  let f := fun x => 8 * π * G * ((L - x) * p x)
  have hp : ContinuousOn f (Icc 0 L) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).mul H.continuous)
  have hi : IntervalIntegrable f volume 0 L := hp.intervalIntegrable_of_Icc h.le
  have hc := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le h.le] at hc
  have ha : ContinuousOn (fun x => 1 - B.area x) (Icc 0 L) :=
    continuousOn_const.sub H.area_continuous
  have hm : L ∈ Icc (0 : ℝ) L := right_mem_Icc.mpr h.le
  have hf := nhdsWithin_le_of_mem (Icc_mem_nhdsLT h)
  rw [← intervalIntegral.integral_const_mul]
  refine le_of_tendsto_of_tendsto ((ha L hm).tendsto.mono_left hf)
    ((hc L hm).tendsto.mono_left hf) ?_
  filter_upwards [Ioo_mem_nhdsLT h] with t ht
  exact H.loss_before t ⟨ht.1.le, ht.2⟩

/-- The entropy on a ray is bounded by an energy moment about the far cut. -/
theorem Slab.moment (H : Slab B G ℏ L p) (hG : 0 < G) (hh : 0 < ℏ) :
    B.entropy L ≤ 2 * π / ℏ * ∫ x in 0..L, (L - x) * p x := by
  have hb := H.bound hG hh
  rw [H.unitArea] at hb
  calc B.entropy L ≤ (1 - B.area L) / (4 * (G * ℏ)) := hb
    _ ≤ (8 * π * G * ∫ x in 0..L, (L - x) * p x) / (4 * (G * ℏ)) :=
      div_le_div_of_nonneg_right H.loss (by positivity)
    _ = _ := by field_simp; ring

/-- Opposite directions count distances from opposite ends of the slab. -/
theorem opposite_moments (hL : 0 ≤ L) (hc : ContinuousOn p (Icc 0 L)) :
    (∫ x in 0..L, (L - x) * p x) + (∫ x in 0..L, (L - x) * p (L - x)) =
      L * ∫ x in 0..L, p x := by
  have hrev := intervalIntegral.integral_comp_sub_left (a := 0) (b := L)
    (fun x => x * p x) L
  simp only [sub_self, sub_zero] at hrev
  rw [hrev, ← intervalIntegral.integral_add (f := fun x => (L - x) * p x)
    (g := fun x => x * p x)
    (((continuousOn_const.sub continuousOn_id).mul hc).intervalIntegrable_of_Icc hL)
    ((continuousOn_id.mul hc).intervalIntegrable_of_Icc hL),
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => by ring

theorem paired_rays (H : Slab B G ℏ L p) (K : Slab C G ℏ L (fun x => p (L - x)))
    (hG : 0 < G) (hh : 0 < ℏ) :
    B.entropy L + C.entropy L ≤ 2 * (π * L / ℏ) * ∫ x in 0..L, p x := by
  have h := add_le_add (H.moment hG hh) (K.moment hG hh)
  rw [← mul_add, opposite_moments H.length H.continuous] at h
  exact h.trans_eq (by ring)

variable {X : Type*} [MeasurableSpace X]

/-- Bekenstein's width bound for a pair of measured sheets. It is enough for the two
total entropies to agree. Fluxes on individual paired rays can differ. -/
theorem width_bound (μ : Measure X) (outward inward : X → Beam) (P : X → ℝ → ℝ)
    (hG : 0 < G) (hh : 0 < ℏ)
    (H : ∀ᵐ y ∂μ, Slab (outward y) G ℏ L (P y))
    (K : ∀ᵐ y ∂μ, Slab (inward y) G ℏ L (fun x => P y (L - x)))
    (ho : Integrable (fun y => (outward y).entropy L) μ)
    (hi : Integrable (fun y => (inward y).entropy L) μ)
    (he : Integrable (fun y => ∫ x in 0..L, P y x) μ)
    (hs : (∫ y, (outward y).entropy L ∂μ) = ∫ y, (inward y).entropy L ∂μ) :
    (∫ y, (outward y).entropy L ∂μ) ≤ π * L / ℏ * ∫ y, (∫ x in 0..L, P y x) ∂μ := by
  have h : (∫ y, (outward y).entropy L + (inward y).entropy L ∂μ) ≤
      ∫ y, 2 * (π * L / ℏ) * (∫ x in 0..L, P y x) ∂μ := by
    refine integral_mono_ae (ho.add hi) (he.const_mul _) ?_
    filter_upwards [H, K] with y hy ky
    exact paired_rays hy ky hG hh
  rw [integral_add ho hi, ← hs, integral_const_mul] at h
  linarith

/-- For a slab of width 2R the bound is S ≤ 2πRE/ℏ, in units c = k_B = 1. -/
theorem bekenstein_bound (μ : Measure X) (outward inward : X → Beam) (P : X → ℝ → ℝ)
    (R : ℝ) (hG : 0 < G) (hh : 0 < ℏ)
    (H : ∀ᵐ y ∂μ, Slab (outward y) G ℏ (2 * R) (P y))
    (K : ∀ᵐ y ∂μ, Slab (inward y) G ℏ (2 * R) (fun x => P y (2 * R - x)))
    (ho : Integrable (fun y => (outward y).entropy (2 * R)) μ)
    (hi : Integrable (fun y => (inward y).entropy (2 * R)) μ)
    (he : Integrable (fun y => ∫ x in 0..2 * R, P y x) μ)
    (hs : (∫ y, (outward y).entropy (2 * R) ∂μ) = ∫ y, (inward y).entropy (2 * R) ∂μ) :
    (∫ y, (outward y).entropy (2 * R) ∂μ) ≤
      2 * π * R * (∫ y, (∫ x in 0..2 * R, P y x) ∂μ) / ℏ := by
  exact (width_bound μ outward inward P hG hh H K ho hi he hs).trans_eq (by ring)

/-! ## A model slab with positive entropy

The hypotheses of `Slab` are not vacuous, even with positive entropy. Take a curvature
tensor whose tidal matrix along the ray is the identity, and the stress that Einstein's
equation with no cosmological term gives it, so the null energy is the constant
`1 / (4πG)`. Rays that start parallel then focus as `cos x`, and the area of a cross
section is `cos² x`. The entropy flux grows from zero at the largest rate the gradient
condition allows. This is a consistency check of the hypotheses, not a model of a
particular body.
-/

open FromAxioms.Horizon

/-- The components of the two-form `e_m ∧ e_1` in an adapted frame. -/
def wedge (m a b : Fin 4) : ℝ :=
  (if a = m ∧ b = 1 then 1 else 0) - (if a = 1 ∧ b = m then 1 else 0)

theorem wedge_skew (m a b : Fin 4) : wedge m a b = -wedge m b a := by
  unfold wedge
  simp only [and_comm]
  ring

/-- A curvature tensor with the two symmetries, built from two two-forms. -/
def modelRiemann : Tensor := fun a b c e =>
  wedge 2 a b * wedge 2 c e + wedge 3 a b * wedge 3 c e

theorem model_symmetries : RiemannSymmetries modelRiemann := by
  constructor
  · intro a b c e
    simp only [modelRiemann]
    rw [wedge_skew 2 a b, wedge_skew 3 a b]
    ring
  · intro a b c e
    simp only [modelRiemann]
    ring

/-- Along the ray the tidal matrix of the model is the identity. -/
theorem model_tidal : tidal modelRiemann = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tidal, modelRiemann, wedge, ray, quad_vec]

theorem quad_smul (c : ℝ) (S : Form) (k : Fin 4 → ℝ) : quad (c • S) k = c * quad S k := by
  simp [quad, Matrix.smul_mulVec, dotProduct_smul]

/-- The model beam. `J = cos x`, `V = -sin x` and the entropy flux is `x / (2Gℏ)`. -/
noncomputable def modelBeam (G ℏ : ℝ) : Beam where
  J x := Real.cos x • (1 : Screen)
  V x := (-Real.sin x) • (1 : Screen)
  R _ := modelRiemann
  T _ := (8 * π * G)⁻¹ • contraction modelRiemann
  s x := x / (2 * (G * ℏ))
  ds _ := 1 / (2 * (G * ℏ))

theorem model_energy (G ℏ x : ℝ) : (modelBeam G ℏ).energy x = (8 * π * G)⁻¹ * 2 := by
  change quad ((8 * π * G)⁻¹ • contraction modelRiemann) ray = _
  rw [quad_smul, ← screen_trace model_symmetries, model_tidal]
  simp

theorem model_area (G ℏ x : ℝ) : (modelBeam G ℏ).area x = Real.cos x ^ 2 := by
  simp [Beam.area, modelBeam]

theorem model_theta_zero (G ℏ : ℝ) : theta (modelBeam G ℏ) 0 = 0 := by
  simp [theta, expansion, deformation, modelBeam]

/-- The beam evolves as required on any affine length up to one. -/
theorem model_evolution {G ℏ L : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (hL0 : 0 ≤ L) (hL : L ≤ 1) :
    (modelBeam G ℏ).Evolution G ℏ L := by
  have hπ : (8 * π * G) ≠ 0 := by positivity
  refine ⟨hL0, fun _ _ => model_symmetries, fun _ _ => ⟨0, ?_⟩, fun x _ => ⟨?_, ?_⟩,
    fun x hx => ?_, ?_, ?_, fun x _ => ?_, fun x _ => ?_⟩
  · change contraction modelRiemann - (8 * π * G) • ((8 * π * G)⁻¹ • contraction modelRiemann)
      = (0 : ℝ) • eta
    rw [smul_smul, mul_inv_cancel₀ hπ, one_smul, sub_self, zero_smul]
  · change HasDerivAt (fun x => Real.cos x • (1 : Screen)) ((-Real.sin x) • (1 : Screen)) x
    rw [hasDerivAt_matrix_iff]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (Real.hasDerivAt_cos x).mul_const _
  · change HasDerivAt (fun x => (-Real.sin x) • (1 : Screen))
      (-(tidal modelRiemann * (Real.cos x • (1 : Screen)))) x
    rw [model_tidal, one_mul, ← neg_smul, hasDerivAt_matrix_iff]
    intro i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    exact (Real.hasDerivAt_sin x).neg.mul_const _
  · rw [model_area]
    have : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
    positivity
  · simp [deformation, modelBeam, Matrix.IsSymm]
  · exact continuousOn_id.div_const _
  · exact (hasDerivAt_id x).div_const _
  · change 1 / (2 * (G * ℏ)) ≤ 2 * π / ℏ * (modelBeam G ℏ).energy x
    rw [model_energy]
    apply le_of_eq
    field_simp
    ring

theorem model_conditions {G ℏ L : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (hL0 : 0 ≤ L) (hL : L ≤ 1) :
    (modelBeam G ℏ).Conditions G ℏ L :=
  (model_evolution hG hh hL0 hL).of_empty_cut hG hh (by simp [modelBeam])
    (model_theta_zero G ℏ).le

/-- The model carries positive entropy across any positive length up to one. -/
theorem model_entropy_pos {G ℏ L : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (hL0 : 0 < L) (hL : L ≤ 1) :
    0 < (modelBeam G ℏ).entropy L := by
  unfold Beam.entropy
  simp only [model_area]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on _ _ hL0
  · exact (by fun_prop : Continuous fun x => (modelBeam G ℏ).s x * Real.cos x ^ 2)
      |>.intervalIntegrable _ _
  · intro x hx
    have : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
    have hs : 0 < (modelBeam G ℏ).s x := by
      change 0 < x / (2 * (G * ℏ))
      exact div_pos hx.1 (by positivity)
    positivity

theorem shear_scalar (t : ℝ) : shear (t • (1 : Screen)) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [shear] <;> ring

/-- **The slab hypotheses can hold with positive entropy.** The model beam meets `Slab`
with the null energy itself as the budget, on any width up to one, and carries positive
entropy. The same beam, read in the opposite direction, has the same constant profile. -/
theorem model_slab {G ℏ L : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (hL0 : 0 < L) (hL : L ≤ 1) :
    Slab (modelBeam G ℏ) G ℏ L (modelBeam G ℏ).energy ∧
      Slab (modelBeam G ℏ) G ℏ L (fun x => (modelBeam G ℏ).energy (L - x)) ∧
      0 < (modelBeam G ℏ).entropy L := by
  have hs : Slab (modelBeam G ℏ) G ℏ L (modelBeam G ℏ).energy := by
    refine shear_free hG (model_conditions hG hh hL0.le hL) (by simp [model_area])
      (model_theta_zero G ℏ) ?_ ?_ ?_
    · rw [show (modelBeam G ℏ).energy = fun _ => (8 * π * G)⁻¹ * 2 from
        funext (model_energy G ℏ)]
      exact continuousOn_const
    · intro x _
      rw [model_energy]
      positivity
    · intro x hx
      have hc : Real.cos x ≠ 0 := (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩).ne'
      have hinv : (Real.cos x • (1 : Screen))⁻¹ = (Real.cos x)⁻¹ • (1 : Screen) :=
        Matrix.inv_eq_right_inv (by simp [smul_smul, inv_mul_cancel₀ hc])
      change shear ((-Real.sin x) • (1 : Screen) * (Real.cos x • (1 : Screen))⁻¹) = 0
      rw [hinv, smul_mul_smul_comm, one_mul]
      exact shear_scalar _
  refine ⟨hs, ?_, model_entropy_pos hG hh hL0 hL⟩
  have he : (fun x => (modelBeam G ℏ).energy (L - x)) = (modelBeam G ℏ).energy := by
    funext x
    simp only [model_energy]
  rw [he]
  exact hs

end FromAxioms.Bekenstein
