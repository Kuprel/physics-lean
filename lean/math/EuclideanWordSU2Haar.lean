import math.EuclideanWordLinks

/-!
# The gauge group SU(2): invariant measure, characters and Wilson's weight

The unit quaternions form the group SU(2). Projecting the volume of the unit ball of ℍ radially
onto the sphere gives a probability measure `haarS` on them. Every linear isometry of ℍ preserves
it, in particular left and right multiplication by a unit quaternion. Under `haarS` the first
complex coordinate `q₀ + i q₁` of a unit quaternion is uniformly distributed on the unit disk
(`disk`).

The characters of SU(2) are `U_j (Re q)`, with the Chebyshev polynomials `U_j` of the second kind.
They are orthonormal (`char_orth`). Averaging Wilson's weight `exp (β (Re (X q⁻¹) - 1))` against
`U_j (Re q)` returns `c β (j+1) / (π β) · U_j (Re X)` (`weight_char`), where `c β m` are the
Fourier coefficients of the weight on the circle. In the disk the integral over SU(2) becomes the
integral over the circle of the odd function `sin ((j+1) φ)`.
-/
namespace Theory.EuclideanWord.SU2Haar
noncomputable section
set_option autoImplicit false

open MeasureTheory Metric Set Filter Topology Real
open scoped InnerProductSpace Quaternion

/-! ## Chebyshev polynomials of the second kind -/

/-- The Chebyshev polynomial `U_j` of the second kind, as a real function. -/
def cheb (j : ℕ) (t : ℝ) : ℝ := (Polynomial.Chebyshev.U ℝ j).eval t

theorem cheb_cont (j : ℕ) : Continuous (cheb j) :=
  (Polynomial.Chebyshev.U ℝ j).continuous

theorem cheb_cos (j : ℕ) (φ : ℝ) : cheb j (cos φ) * sin φ = sin ((j + 1) * φ) := by
  simp [cheb]

theorem cheb_zero (t : ℝ) : cheb 0 t = 1 := by simp [cheb]

theorem cheb_one (t : ℝ) : cheb 1 t = 2 * t := by simp [cheb]

theorem cheb_succ (j : ℕ) (t : ℝ) : 2 * t * cheb (j + 1) t = cheb (j + 2) t + cheb j t := by
  have h := congrArg (Polynomial.eval t) (Polynomial.Chebyshev.U_add_two ℝ (j : ℤ))
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] at h
  simp only [cheb, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith

/-! ## The unit quaternions and their invariant measure -/

/-- The unit quaternions: the group SU(2). -/
abbrev SU2 := ↥(sphere (0:ℍ) 1)

scoped instance : MeasurableSpace ℍ := borel ℍ
scoped instance : BorelSpace ℍ := ⟨rfl⟩

theorem finrank_H : Module.finrank ℝ ℍ = 4 := Quaternion.finrank_eq_four

theorem norm_su2 (x : SU2) : ‖(x : ℍ)‖ = 1 := norm_eq_of_mem_sphere x

theorem inv_eq_star (x : SU2) : (x : ℍ)⁻¹ = star (x : ℍ) := by
  apply inv_eq_of_mul_eq_one_right
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, norm_su2, mul_one,
    Quaternion.coe_one]

theorem mem_su2 {q : ℍ} (h : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) :
    q ∈ sphere (0:ℍ) 1 := by
  have h2 : ‖q‖ * ‖q‖ = 1 := by
    rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    exact h
  rw [mem_sphere_zero_iff_norm]
  exact (mul_self_eq_one_iff.mp h2).resolve_right (by linarith [norm_nonneg q])

open Classical in
/-- Radial projection onto the unit sphere, with the value `1` at the origin. -/
def nrmV (q : ℍ) : ℍ := if q = 0 then 1 else ‖q‖⁻¹ • q

theorem nrmV_mem (q : ℍ) : nrmV q ∈ sphere (0:ℍ) 1 := by
  rw [mem_sphere_zero_iff_norm, nrmV]
  split_ifs with h
  · exact norm_one
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- Radial projection onto SU(2). -/
def nrm (q : ℍ) : SU2 := ⟨nrmV q, nrmV_mem q⟩

theorem nrm_coe {q : ℍ} (h : q ≠ 0) : (nrm q : ℍ) = ‖q‖⁻¹ • q := by
  show nrmV q = _
  rw [nrmV, ite_eq_right h]

theorem nrmV_meas : Measurable nrmV := by
  unfold nrmV
  exact Measurable.ite (measurableSet_singleton (0:ℍ)) measurable_const
    (measurable_norm.inv.smul measurable_id)

theorem nrm_meas : Measurable nrm := nrmV_meas.subtype_mk

/-- **The invariant probability measure on SU(2):** the normalized volume of the unit ball of ℍ,
projected radially onto the sphere. -/
def haarS : Measure SU2 :=
  ENNReal.ofReal (2 / π ^ 2) • (volume.restrict (ball (0:ℍ) 1)).map nrm

theorem ball_vol : volume (ball (0:ℍ) 1) = ENNReal.ofReal (π ^ 2 / 2) := by
  rw [InnerProductSpace.volume_ball_of_dim_even (k := 2) (by rw [finrank_H]) (0:ℍ) 1]
  simp [Nat.factorial]

instance : IsProbabilityMeasure haarS := by
  constructor
  rw [haarS, smul_apply, Measure.map_apply nrm_meas MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, ball_vol, smul_eq_mul,
    ← ENNReal.ofReal_mul (by positivity)]
  have hπ : π ≠ 0 := pi_ne_zero
  have e : 2 / π ^ 2 * (π ^ 2 / 2) = 1 := by field_simp
  rw [e, ENNReal.ofReal_one]

/-- A linear isometry of ℍ, restricted to the unit sphere. -/
def rot (L : ℍ ≃ₗᵢ[ℝ] ℍ) (x : SU2) : SU2 :=
  ⟨L x, by rw [mem_sphere_zero_iff_norm, L.norm_map, norm_su2]⟩

theorem rot_meas (L : ℍ ≃ₗᵢ[ℝ] ℍ) : Measurable (rot L) :=
  (L.continuous.measurable.comp measurable_subtypeVal).subtype_mk

theorem rot_nrm (L : ℍ ≃ₗᵢ[ℝ] ℍ) {q : ℍ} (hq : q ≠ 0) : rot L (nrm q) = nrm (L q) := by
  have hq' : L q ≠ 0 := fun h => hq (L.injective (h.trans L.map_zero.symm))
  apply Subtype.ext
  show L (nrm q : ℍ) = (nrm (L q) : ℍ)
  rw [nrm_coe hq, nrm_coe hq', L.map_smul, L.norm_map]

/-- **Every linear isometry of ℍ preserves the measure.** -/
theorem haarS_map (L : ℍ ≃ₗᵢ[ℝ] ℍ) : haarS.map (rot L) = haarS := by
  have hball : (L : ℍ → ℍ) ⁻¹' ball (0:ℍ) 1 = ball 0 1 := by
    ext q
    simp only [Set.mem_preimage, mem_ball_zero_iff, LinearIsometryEquiv.norm_map]
  have hpres : (volume.restrict (ball (0:ℍ) 1)).map L = volume.restrict (ball (0:ℍ) 1) := by
    conv_lhs => rw [← hball]
    rw [← Measure.restrict_map L.continuous.measurable measurableSet_ball,
      L.measurePreserving.map_eq]
  have hae : (rot L ∘ nrm) =ᵐ[volume.restrict (ball (0:ℍ) 1)] (nrm ∘ L) := by
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (0:ℍ))] with q hq
    exact rot_nrm L hq
  rw [haarS, Measure.map_smul _ (rot_meas L).aemeasurable, Measure.map_map (rot_meas L) nrm_meas,
    Measure.map_congr hae,
    ← Measure.map_map nrm_meas L.continuous.measurable, hpres]

theorem integral_rot (L : ℍ ≃ₗᵢ[ℝ] ℍ) (f : SU2 → ℝ) (hf : Continuous f) :
    ∫ x, f (rot L x) ∂haarS = ∫ x, f x ∂haarS := by
  conv_rhs => rw [← haarS_map L]
  rw [integral_map (rot_meas L).aemeasurable hf.aestronglyMeasurable]

/-- Left multiplication by a unit quaternion, a linear isometry of ℍ. -/
def mulL (a : SU2) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := (a : ℍ) * q
  invFun q := (a : ℍ)⁻¹ * q
  map_add' := mul_add _
  map_smul' c q := mul_smul_comm c (a : ℍ) q
  left_inv q := inv_mul_cancel_left₀ (ne_zero_of_mem_unit_sphere a) q
  right_inv q := mul_inv_cancel_left₀ (ne_zero_of_mem_unit_sphere a) q
  norm_map' q := by
    show ‖(a : ℍ) * q‖ = ‖q‖
    rw [norm_mul, norm_su2, one_mul]

/-- Right multiplication by a unit quaternion, a linear isometry of ℍ. -/
def mulR (a : SU2) : ℍ ≃ₗᵢ[ℝ] ℍ where
  toFun q := q * (a : ℍ)
  invFun q := q * (a : ℍ)⁻¹
  map_add' x y := add_mul x y _
  map_smul' c q := smul_mul_assoc c q (a : ℍ)
  left_inv q := mul_inv_cancel_right₀ (ne_zero_of_mem_unit_sphere a) q
  right_inv q := inv_mul_cancel_right₀ (ne_zero_of_mem_unit_sphere a) q
  norm_map' q := by
    show ‖q * (a : ℍ)‖ = ‖q‖
    rw [norm_mul, norm_su2, mul_one]

instance : haarS.IsMulLeftInvariant :=
  ⟨fun a => by
    have e : (fun x : SU2 => a * x) = rot (mulL a) := funext fun x => Subtype.ext rfl
    rw [e, haarS_map]⟩

instance : haarS.IsMulRightInvariant :=
  ⟨fun a => by
    have e : (fun x : SU2 => x * a) = rot (mulR a) := funext fun x => Subtype.ext rfl
    rw [e, haarS_map]⟩

/-! ## The first complex coordinate is uniform on the disk -/

/-- The complex coordinate `q₀ + i q₁` of a quaternion. -/
def zc (q : ℍ) : ℂ := ⟨q.re, q.imI⟩

/-- The complex coordinate `q₂ + i q₃` of a quaternion. -/
def zd (q : ℍ) : ℂ := ⟨q.imJ, q.imK⟩

theorem zc_eq (q : ℍ) : zc q = (q.re : ℂ) + (q.imI : ℂ) * Complex.I :=
  Complex.ext (by simp [zc]) (by simp [zc])

theorem zd_eq (q : ℍ) : zd q = (q.imJ : ℂ) + (q.imK : ℂ) * Complex.I :=
  Complex.ext (by simp [zd]) (by simp [zd])

theorem zc_cont : Continuous zc := by
  rw [show zc = fun q : ℍ => (q.re : ℂ) + (q.imI : ℂ) * Complex.I from funext zc_eq]
  have h1 := Quaternion.continuous_re
  have h2 := Quaternion.continuous_imI
  fun_prop

theorem zc_smul (c : ℝ) (q : ℍ) : zc (c • q) = c • zc q :=
  Complex.ext (by simp [zc]) (by simp [zc])

theorem norm_sq_H (q : ℍ) : ‖q‖ ^ 2 = ‖zc q‖ ^ 2 + ‖zd q‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    Complex.sq_norm, zc, zd, Complex.normSq_mk, Complex.normSq_mk]
  ring

/-- The real-linear equivalence `ℍ ≃ ℂ × ℂ`. -/
def pairLin : ℍ ≃ₗ[ℝ] ℂ × ℂ where
  toFun q := (zc q, zd q)
  invFun p := ⟨p.1.re, p.1.im, p.2.re, p.2.im⟩
  map_add' x y := by
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [zc, zd]
  map_smul' c x := by
    refine Prod.ext ?_ ?_ <;> apply Complex.ext <;> simp [zc, zd]
  left_inv q := by ext <;> simp [zc, zd]
  right_inv p := by ext <;> simp [zc, zd]

/-- ℍ is isometric to `ℂ²` with the Euclidean norm. -/
def toPair : ℍ ≃ₗᵢ[ℝ] WithLp 2 (ℂ × ℂ) :=
  { pairLin.trans (WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).symm with
    norm_map' := fun q => by
      show ‖WithLp.toLp 2 (zc q, zd q)‖ = ‖q‖
      rw [WithLp.prod_norm_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd]
      rw [← norm_sq_H, Real.sqrt_sq (norm_nonneg q)] }

/-- The coordinates `(zc, zd)` as a measurable equivalence. -/
def pairE : ℍ ≃ᵐ ℂ × ℂ :=
  toPair.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (ℂ × ℂ)).symm

theorem pairE_apply (q : ℍ) : pairE q = (zc q, zd q) := rfl

theorem pairE_pres : MeasurePreserving pairE volume volume :=
  (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℂ ℂ).comp toPair.measurePreserving

theorem vol_disk : volume.real (ball (0:ℂ) 1) = π := by
  simp [Measure.real, Complex.volume_ball]

/-- A unit-disk bound: `‖a‖² ≤ s` gives `‖(√s)⁻¹ • a‖ ≤ 1`. -/
theorem norm_inv_sqrt_smul_le (a : ℂ) {s : ℝ} (hs : ‖a‖ ^ 2 ≤ s) : ‖(√s)⁻¹ • a‖ ≤ 1 := by
  rcases (Real.sqrt_nonneg s).eq_or_lt with h0 | h0
  · rw [← h0, inv_zero, zero_smul, norm_zero]
    exact zero_le_one
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
    exact Real.le_sqrt_of_sq_le hs

section Disk
variable (G : ℂ → ℝ) (hG : Continuous G)

/-- The integrand on `ℂ × ℂ`. -/
def Fp (p : ℂ × ℂ) : ℝ :=
  if ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1 then G ((√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))⁻¹ • p.1) else 0

/-- The integrand after the radial integral over the second coordinate. -/
def ga (a : ℂ) (u : ℝ) : ℝ := if u < 1 then G ((√u)⁻¹ • a) else 0

/-- The integrand on `ℂ × ℝ` before the scaling. -/
def Ψ (a : ℂ) (u : ℝ) : ℝ := if ‖a‖ ^ 2 < u ∧ u < 1 then G ((√u)⁻¹ • a) else 0

include hG

theorem G_bound : ∃ M, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖G w‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hG.continuousOn
  exact ⟨M, fun w hw => hM w (mem_closedBall_zero_iff.mpr hw)⟩

theorem Fp_int : Integrable (Fp G) (volume : Measure (ℂ × ℂ)) := by
  obtain ⟨M, hM⟩ := G_bound G hG
  set S : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < 1}
  have hS : MeasurableSet S :=
    measurableSet_lt ((measurable_fst.norm.pow_const 2).add (measurable_snd.norm.pow_const 2))
      measurable_const
  have hSb : volume S ≠ ⊤ := by
    refine (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun p hp => ?_
    have h1 : ‖p.1‖ ^ 2 < 1 := by have := sq_nonneg ‖p.2‖; simp only [S, mem_ofPred_eq] at hp; linarith
    have h2 : ‖p.2‖ ^ 2 < 1 := by have := sq_nonneg ‖p.1‖; simp only [S, mem_ofPred_eq] at hp; linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact ⟨((sq_lt_one_iff₀ (norm_nonneg _)).mp h1).le, ((sq_lt_one_iff₀ (norm_nonneg _)).mp h2).le⟩
  have hmeas : Measurable fun p : ℂ × ℂ => G ((√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))⁻¹ • p.1) :=
    hG.measurable.comp
      (((measurable_fst.norm.pow_const 2).add (measurable_snd.norm.pow_const 2)).sqrt.inv.smul
        measurable_fst)
  have hon : IntegrableOn (fun p : ℂ × ℂ => G ((√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))⁻¹ • p.1)) S :=
    Measure.integrableOn_of_bounded hSb hmeas.aestronglyMeasurable (M := M)
      ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun p hp =>
        hM _ (norm_inv_sqrt_smul_le _ (by linarith [sq_nonneg ‖p.2‖]))))
  have e : Fp G = S.indicator fun p : ℂ × ℂ => G ((√(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))⁻¹ • p.1) := by
    ext p
    simp only [Fp, Set.indicator, S, mem_ofPred_eq]
  rw [e]
  exact hon.integrable_indicator hS

theorem Ψ_int : Integrable (Function.uncurry (Ψ G)) (volume.prod volume) := by
  obtain ⟨M, hM⟩ := G_bound G hG
  set R : Set (ℂ × ℝ) := {p | ‖p.1‖ ^ 2 < p.2} ∩ {p | p.2 < 1}
  have hR : MeasurableSet R :=
    (measurableSet_lt (measurable_fst.norm.pow_const 2) measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const)
  have hRb : (volume.prod volume) R ≠ ⊤ := by
    refine (Bornology.IsBounded.measure_lt_top ?_).ne
    refine (isBounded_closedBall (x := (0 : ℂ × ℝ)) (r := 1)).subset fun p hp => ?_
    obtain ⟨h1, h2⟩ := hp
    simp only [mem_ofPred_eq] at h1 h2
    have h0 : 0 ≤ p.2 := le_trans (sq_nonneg _) h1.le
    have h3 : ‖p.1‖ ^ 2 < 1 := by linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_of_nonneg h0]
    exact ⟨((sq_lt_one_iff₀ (norm_nonneg _)).mp h3).le, h2.le⟩
  have hmeas : Measurable fun p : ℂ × ℝ => G ((√p.2)⁻¹ • p.1) :=
    hG.measurable.comp (measurable_snd.sqrt.inv.smul measurable_fst)
  have hon : IntegrableOn (fun p : ℂ × ℝ => G ((√p.2)⁻¹ • p.1)) R (volume.prod volume) :=
    Measure.integrableOn_of_bounded hRb hmeas.aestronglyMeasurable (M := M)
      ((ae_restrict_iff' hR).mpr (Eventually.of_forall fun p hp =>
        hM _ (norm_inv_sqrt_smul_le _ hp.1.le)))
  have e : Function.uncurry (Ψ G) = R.indicator fun p : ℂ × ℝ => G ((√p.2)⁻¹ • p.1) := by
    ext p
    simp only [Function.uncurry, Ψ, Set.indicator, R, mem_inter_iff, mem_ofPred_eq]
  rw [e]
  exact hon.integrable_indicator hR

omit hG in
/-- The radial integral over the second coordinate. -/
theorem inner_slice (a : ℂ) :
    ∫ b, Fp G (a, b) = π * ∫ u in Ioi (‖a‖ ^ 2), ga G a u := by
  set fa : ℝ → ℝ := fun s =>
    if ‖a‖ ^ 2 + s ^ 2 < 1 then G ((√(‖a‖ ^ 2 + s ^ 2))⁻¹ • a) else 0
  have e1 : ∫ b, Fp G (a, b) = ∫ b : ℂ, fa ‖b‖ := rfl
  rw [e1, integral_fun_norm_addHaar volume fa, Complex.finrank_real_complex, vol_disk]
  -- the substitution `u = ‖a‖² + s²`
  have himg : (fun s : ℝ => ‖a‖ ^ 2 + s ^ 2) '' Ioi 0 = Ioi (‖a‖ ^ 2) := by
    ext u
    constructor
    · rintro ⟨s, hs, rfl⟩
      simp only [mem_Ioi] at hs ⊢
      nlinarith
    · intro hu
      simp only [mem_Ioi] at hu
      refine ⟨√(u - ‖a‖ ^ 2), Real.sqrt_pos.mpr (by linarith), ?_⟩
      simp only
      rw [Real.sq_sqrt (by linarith)]
      ring
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0:ℝ))
    (f := fun s => ‖a‖ ^ 2 + s ^ 2) (f' := fun s => 2 * s) measurableSet_Ioi
    (fun s _ => ((hasDerivAt_pow 2 s).const_add (‖a‖ ^ 2)).hasDerivWithinAt.congr_deriv
      (by norm_num))
    (fun s hs t ht hst => by
      simp only [mem_Ioi] at hs ht
      have : s ^ 2 = t ^ 2 := by simpa using hst
      exact (sq_eq_sq₀ hs.le ht.le).mp this) (ga G a)
  rw [himg] at hsub
  rw [hsub]
  have e2 : ∫ s in Ioi (0:ℝ), |2 * s| • ga G a (‖a‖ ^ 2 + s ^ 2) =
      2 * ∫ s in Ioi (0:ℝ), s ^ (2 - 1) • fa s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
    simp only [mem_Ioi] at hs
    simp only [abs_of_pos (by linarith : (0:ℝ) < 2 * s), smul_eq_mul, ga, fa]
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
    ring
  rw [e2]
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

omit hG in
theorem slice_swap (u : ℝ) :
    ∫ a, Ψ G a u = (Ioo (0:ℝ) 1).indicator (fun u => u * ∫ w in ball (0:ℂ) 1, G w) u := by
  by_cases hu : u ∈ Ioo (0:ℝ) 1
  · rw [Set.indicator_of_mem hu]
    obtain ⟨hu0, hu1⟩ := hu
    have e : ∀ a : ℂ, Ψ G a u = (ball (0:ℂ) 1).indicator G ((√u)⁻¹ • a) := by
      intro a
      have hs : 0 < √u := Real.sqrt_pos.mpr hu0
      have key : ‖a‖ ^ 2 < u ↔ (√u)⁻¹ • a ∈ ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs,
          mul_one, Real.lt_sqrt (norm_nonneg a)]
      by_cases h : ‖a‖ ^ 2 < u
      · rw [Ψ, ite_eq_left ⟨h, hu1⟩, Set.indicator_of_mem (key.mp h)]
      · rw [Ψ, ite_eq_right (fun h' => h h'.1), Set.indicator_of_notMem (fun h' => h (key.mpr h'))]
    simp_rw [e]
    rw [Measure.integral_comp_inv_smul_of_nonneg volume _ (Real.sqrt_nonneg u),
      Complex.finrank_real_complex, Real.sq_sqrt hu0.le, integral_indicator measurableSet_ball,
      smul_eq_mul]
  · rw [Set.indicator_of_notMem hu]
    have e : ∀ a : ℂ, Ψ G a u = 0 := by
      intro a
      rw [Ψ, ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hu ⟨lt_of_le_of_lt (sq_nonneg _) h1, h2⟩
    simp_rw [e]
    exact integral_zero _ _

/-- **The ball integral.** -/
theorem ball_integral :
    ∫ q in ball (0:ℍ) 1, G (‖q‖⁻¹ • zc q) = π / 2 * ∫ w in ball (0:ℂ) 1, G w := by
  -- transport to `ℂ × ℂ`
  have e1 : ∀ q : ℍ, (ball (0:ℍ) 1).indicator (fun q => G (‖q‖⁻¹ • zc q)) q = Fp G (pairE q) := by
    intro q
    have h1 : ‖q‖ = √(‖zc q‖ ^ 2 + ‖zd q‖ ^ 2) := by
      rw [← norm_sq_H, Real.sqrt_sq (norm_nonneg q)]
    have key : q ∈ ball (0:ℍ) 1 ↔ ‖zc q‖ ^ 2 + ‖zd q‖ ^ 2 < 1 := by
      rw [mem_ball_zero_iff, ← norm_sq_H, sq_lt_one_iff₀ (norm_nonneg q)]
    rw [pairE_apply, Fp]
    by_cases h : q ∈ ball (0:ℍ) 1
    · rw [Set.indicator_of_mem h, ite_eq_left (key.mp h), h1]
    · rw [Set.indicator_of_notMem h, ite_eq_right (fun h' => h (key.mpr h'))]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [e1]
  rw [pairE_pres.integral_comp' (Fp G)]
  -- Fubini, and the radial integral over the second coordinate
  rw [show (volume : Measure (ℂ × ℂ)) = volume.prod volume from rfl,
    integral_prod _ (Fp_int G hG)]
  simp_rw [inner_slice G]
  rw [integral_const_mul]
  -- write the inner integral over `ℝ` and swap
  have e2 : ∀ a : ℂ, ∫ u in Ioi (‖a‖ ^ 2), ga G a u = ∫ u, Ψ G a u := by
    intro a
    rw [← integral_indicator measurableSet_Ioi]
    congr 1
    ext u
    simp only [Set.indicator, mem_Ioi, ga, Ψ]
    by_cases h1 : ‖a‖ ^ 2 < u
    · simp [h1]
    · simp [h1]
  simp_rw [e2]
  rw [integral_integral_swap (Ψ_int G hG)]
  simp_rw [slice_swap G]
  rw [integral_indicator measurableSet_Ioo, integral_mul_const, integral_Ioc_eq_integral_Ioo.symm,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  ring

/-- **The disk formula.** Under the invariant measure the coordinate `q₀ + i q₁` of a unit
quaternion is uniformly distributed on the unit disk. -/
theorem disk : ∫ x, G (zc x) ∂haarS = (1 / π) * ∫ w in ball (0:ℂ) 1, G w := by
  have h1 : ∫ x, G (zc x) ∂haarS = 2 / π ^ 2 * ∫ q in ball (0:ℍ) 1, G (zc (nrm q)) := by
    rw [haarS, integral_smul_measure, integral_map (f := fun x : SU2 => G (zc x))
      nrm_meas.aemeasurable (hG.comp (zc_cont.comp continuous_subtypeVal)).aestronglyMeasurable,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have h2 : ∫ q in ball (0:ℍ) 1, G (zc (nrm q)) = ∫ q in ball (0:ℍ) 1, G (‖q‖⁻¹ • zc q) := by
    refine setIntegral_congr_ae measurableSet_ball ?_
    filter_upwards [Measure.ae_ne volume (0:ℍ)] with q hq _
    rw [nrm_coe hq, zc_smul]
  rw [h1, h2, ball_integral G hG]
  have hπ : π ≠ 0 := pi_ne_zero
  field_simp

end Disk

/-! ## Integrals over the disk by vertical slices -/

theorem disk_slices (g h : ℝ → ℝ) (hg : Continuous g) (hh : Continuous h) :
    ∫ w in ball (0:ℂ) 1, g w.re * h w.im =
      ∫ x in (-1:ℝ)..1, g x * ∫ y in (-√(1 - x ^ 2))..√(1 - x ^ 2), h y := by
  set Φ : ℝ × ℝ → ℝ := fun p => if p.1 ^ 2 + p.2 ^ 2 < 1 then g p.1 * h p.2 else 0
  have key : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 ↔ y ∈ Ioo (-√(1 - x ^ 2)) (√(1 - x ^ 2)) := by
    intro x y
    rw [mem_Ioo, ← abs_lt, Real.lt_sqrt (abs_nonneg y), sq_abs]
    constructor <;> intro h <;> linarith
  have e1 : ∀ w : ℂ, (ball (0:ℂ) 1).indicator (fun w => g w.re * h w.im) w =
      Φ (Complex.measurableEquivRealProd w) := by
    intro w
    have hw : w ∈ ball (0:ℂ) 1 ↔ w.re ^ 2 + w.im ^ 2 < 1 := by
      rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg w), Complex.sq_norm,
        Complex.normSq_apply, sq, sq]
    rw [Complex.measurableEquivRealProd_apply]
    by_cases h' : w ∈ ball (0:ℂ) 1
    · rw [Set.indicator_of_mem h']
      simp only [Φ, ite_eq_left (hw.mp h')]
    · rw [Set.indicator_of_notMem h']
      simp only [Φ, ite_eq_right (fun h'' => h' (hw.mpr h''))]
  rw [← integral_indicator measurableSet_ball]
  simp_rw [e1]
  rw [Complex.volume_preserving_equiv_real_prod.integral_comp' Φ]
  -- Fubini
  have hint : Integrable Φ (volume : Measure (ℝ × ℝ)) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_bound_of_continuousOn
      ((hg.comp continuous_fst).mul (hh.comp continuous_snd)).continuousOn
    set D : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < 1}
    have hD : MeasurableSet D :=
      measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))
        measurable_const
    have hDsub : D ⊆ closedBall (0 : ℝ × ℝ) 1 := by
      intro p hp
      simp only [D, mem_ofPred_eq] at hp
      have h1 : p.1 ^ 2 < 1 := by nlinarith [sq_nonneg p.2]
      have h2 : p.2 ^ 2 < 1 := by nlinarith [sq_nonneg p.1]
      rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
        Real.norm_eq_abs]
      exact ⟨(abs_lt.mpr ⟨by nlinarith, by nlinarith⟩).le, (abs_lt.mpr ⟨by nlinarith, by nlinarith⟩).le⟩
    have hon : IntegrableOn (fun p : ℝ × ℝ => g p.1 * h p.2) D :=
      Measure.integrableOn_of_bounded
        ((measure_mono hDsub).trans_lt measure_closedBall_lt_top).ne
        ((hg.comp continuous_fst).mul (hh.comp continuous_snd)).aestronglyMeasurable (M := M)
        ((ae_restrict_iff' hD).mpr (Eventually.of_forall fun p hp => hM p (hDsub hp)))
    have e : Φ = D.indicator fun p : ℝ × ℝ => g p.1 * h p.2 := by
      ext p
      simp only [Φ, Set.indicator, D, mem_ofPred_eq]
    rw [e]
    exact hon.integrable_indicator hD
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, integral_prod _ hint]
  -- the vertical slices
  have e2 : ∀ x : ℝ, ∫ y, Φ (x, y) = g x * ∫ y in (-√(1 - x ^ 2))..√(1 - x ^ 2), h y := by
    intro x
    have e3 : ∀ y, Φ (x, y) = (Ioo (-√(1 - x ^ 2)) (√(1 - x ^ 2))).indicator
        (fun y => g x * h y) y := by
      intro y
      by_cases hy : x ^ 2 + y ^ 2 < 1
      · simp only [Φ, ite_eq_left hy, Set.indicator_of_mem ((key x y).mp hy)]
      · simp only [Φ, ite_eq_right hy, Set.indicator_of_notMem (fun h' => hy ((key x y).mpr h'))]
    simp_rw [e3]
    rw [integral_indicator measurableSet_Ioo, integral_const_mul,
      intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg (1 - x ^ 2)]),
      integral_Ioc_eq_integral_Ioo]
  simp_rw [e2]
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
  have hx2 : 1 - x ^ 2 ≤ 0 := by
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hx | hx <;> nlinarith
  rw [Real.sqrt_eq_zero'.mpr hx2, neg_zero, intervalIntegral.integral_same, mul_zero]

theorem cos_subst (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x in (-1:ℝ)..1, f x = ∫ φ in (0:ℝ)..π, f (cos φ) * sin φ := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π) (f := cos)
    (f' := fun φ => -sin φ) (g := f) (fun φ _ => hasDerivAt_cos φ)
    continuous_sin.neg.continuousOn hf
  rw [cos_zero, cos_pi, intervalIntegral.integral_symm (-1) 1] at h
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at h
  linarith

theorem exp_slice {b : ℝ} (hb : b ≠ 0) (s : ℝ) :
    ∫ y in (-s)..s, exp (b * y) = (exp (b * s) - exp (-(b * s))) / b := by
  rw [intervalIntegral.integral_comp_mul_left (fun y => exp y) hb, integral_exp, mul_neg,
    smul_eq_mul]
  field_simp

/-! ## The circle integral of an odd function -/

theorem w_even (β u : ℝ) : Bessel.w β (-u) = Bessel.w β u := by
  simp only [Bessel.w, cos_neg]

theorem odd_part (β θ : ℝ) (m : ℕ) :
    ∫ φ in (0:ℝ)..π, sin (m * φ) * (Bessel.w β (θ - φ) - Bessel.w β (θ + φ)) =
      sin (m * θ) * Bessel.c β m := by
  have hw := Bessel.w_cont β
  set F : ℝ → ℝ := fun φ => sin (m * φ) * Bessel.w β (θ - φ) with hF
  have hFc : Continuous F := by
    simp only [hF]
    exact (continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (hw.comp (continuous_const.sub continuous_id))
  have hGc : Continuous fun φ : ℝ => sin (m * φ) * Bessel.w β (θ + φ) :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).mul
      (hw.comp (continuous_const.add continuous_id))
  -- reflect the second half
  have e2 : ∫ φ in (0:ℝ)..π, sin (m * φ) * Bessel.w β (θ + φ) = -∫ φ in (-π)..0, F φ := by
    have h := intervalIntegral.integral_comp_neg (a := -π) (b := 0)
      (fun φ : ℝ => sin (m * φ) * Bessel.w β (θ + φ))
    simp only [neg_zero, neg_neg] at h
    rw [← h, ← intervalIntegral.integral_neg]
    congr 1
    ext φ
    simp only [hF, mul_neg, sin_neg, neg_mul, ← sub_eq_add_neg]
  have e1 : ∫ φ in (0:ℝ)..π, sin (m * φ) * (Bessel.w β (θ - φ) - Bessel.w β (θ + φ)) =
      ∫ φ in (-π)..π, F φ := by
    have hs : ∫ φ in (0:ℝ)..π, sin (m * φ) * (Bessel.w β (θ - φ) - Bessel.w β (θ + φ)) =
        (∫ φ in (0:ℝ)..π, F φ) - ∫ φ in (0:ℝ)..π, sin (m * φ) * Bessel.w β (θ + φ) := by
      rw [← intervalIntegral.integral_sub (hFc.intervalIntegrable _ _)
        (hGc.intervalIntegrable _ _)]
      congr 1
      ext φ
      simp only [hF]
      ring
    rw [hs, e2, sub_neg_eq_add, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hFc.intervalIntegrable _ _)
        (hFc.intervalIntegrable _ _)]
  rw [e1]
  -- substitute `φ = θ - u`
  set f : ℝ → ℝ := fun u => sin (m * (θ - u)) * Bessel.w β u with hf
  have e3 : ∫ φ in (-π)..π, F φ = ∫ u in (θ - π)..(θ - π + 2 * π), f u := by
    have h := intervalIntegral.integral_comp_sub_left (a := -π) (b := π) f θ
    rw [show θ - -π = θ - π + 2 * π by ring] at h
    rw [← h]
    congr 1
    ext φ
    simp only [hF, hf, sub_sub_cancel]
  have hper : Function.Periodic f (2 * π) := by
    intro u
    simp only [hf, Bessel.w, cos_add_two_pi]
    congr 1
    rw [show (m : ℝ) * (θ - (u + 2 * π)) = m * (θ - u) - m * (2 * π) by ring,
      sin_sub_nat_mul_two_pi]
  rw [e3, hper.intervalIntegral_add_eq (θ - π) (-π), show -π + 2 * π = π by ring]
  -- expand and drop the odd part
  have hcos : Continuous fun u : ℝ => Bessel.w β u * cos (m * u) :=
    hw.mul (continuous_cos.comp (continuous_const.mul continuous_id))
  have hsin : Continuous fun u : ℝ => Bessel.w β u * sin (m * u) :=
    hw.mul (continuous_sin.comp (continuous_const.mul continuous_id))
  have e4 : ∫ u in (-π)..π, f u = sin (m * θ) * (∫ u in (-π)..π, Bessel.w β u * cos (m * u)) -
      cos (m * θ) * ∫ u in (-π)..π, Bessel.w β u * sin (m * u) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((hcos.const_mul _).intervalIntegrable _ _)
        ((hsin.const_mul _).intervalIntegrable _ _)]
    congr 1
    ext u
    simp only [hf, mul_sub, sin_sub]
    ring
  have hodd : ∫ u in (-π)..π, Bessel.w β u * sin (m * u) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -π) (b := π)
      (fun u : ℝ => Bessel.w β u * sin (m * u))
    simp only [neg_neg, w_even, mul_neg, sin_neg, intervalIntegral.integral_neg] at h
    linarith
  rw [e4, hodd, mul_zero, sub_zero, Bessel.c]

/-! ## Wilson's weight against the characters -/

/-- Wilson's weight of a unit quaternion, divided by its maximum. -/
def wt (β : ℝ) (x : SU2) : ℝ := exp (β * ((x : ℍ).re - 1))

theorem wt_cont (β : ℝ) : Continuous (wt β) := by
  unfold wt
  have := Quaternion.continuous_re.comp (continuous_subtypeVal (p := (· ∈ sphere (0:ℍ) 1)))
  fun_prop

/-- The eigenvalue of the character `U_j`. -/
def lam (β : ℝ) (j : ℕ) : ℝ := Bessel.c β (j + 1) / (π * β)

theorem re_mul_inv (X x : SU2) : ((X * x⁻¹ : SU2) : ℍ).re = ⟪(X : ℍ), (x : ℍ)⟫_ℝ := by
  rw [Metric.unitSphere.coe_mul, Metric.unitSphere.coe_inv, inv_eq_star, Quaternion.inner_def]

theorem re_eq_inner (q : ℍ) : q.re = ⟪q, (1 : ℍ)⟫_ℝ := by
  rw [Quaternion.inner_def, star_one, mul_one]

theorem inner_coords (a b : ℍ) :
    ⟪a, b⟫_ℝ = a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  ring

/-- The quaternion with coordinates `(a, b, c, d)`. -/
def qmk (a b c d : ℝ) : ℍ := ⟨a, b, c, d⟩

@[simp] theorem qmk_re (a b c d : ℝ) : (qmk a b c d).re = a := rfl
@[simp] theorem qmk_imI (a b c d : ℝ) : (qmk a b c d).imI = b := rfl
@[simp] theorem qmk_imJ (a b c d : ℝ) : (qmk a b c d).imJ = c := rfl
@[simp] theorem qmk_imK (a b c d : ℝ) : (qmk a b c d).imK = d := rfl

/-- The unit quaternion `cos θ + i sin θ`. -/
def tor (θ : ℝ) : SU2 :=
  ⟨qmk (cos θ) (sin θ) 0 0, mem_su2 (by
    simp only [qmk_re, qmk_imI, qmk_imJ, qmk_imK]
    nlinarith [cos_sq_add_sin_sq θ])⟩

theorem tor_coe (θ : ℝ) : (tor θ : ℍ) = qmk (cos θ) (sin θ) 0 0 := rfl

theorem tor_cont : Continuous tor := by
  have e : (fun θ => qmk (cos θ) (sin θ) 0 0) =
      fun θ => cos θ • (1 : ℍ) + sin θ • qmk 0 1 0 0 := by
    funext θ
    ext <;> simp
  have h : Continuous fun θ => qmk (cos θ) (sin θ) 0 0 := by
    rw [e]
    exact (continuous_cos.smul continuous_const).add (continuous_sin.smul continuous_const)
  exact h.subtype_mk _

theorem inner_tor (θ : ℝ) (x : SU2) :
    ⟪((tor θ : SU2) : ℍ), (x : ℍ)⟫_ℝ = (zc x).re * cos θ + (zc x).im * sin θ := by
  rw [inner_coords, tor_coe]
  simp only [qmk_re, qmk_imI, qmk_imJ, qmk_imK, zc]
  ring

theorem sin_sqrt {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ π) : √(1 - cos φ ^ 2) = sin φ := by
  rw [← sin_sq, Real.sqrt_sq (sin_nonneg_of_nonneg_of_le_pi h0 h1)]

/-- **The torus case.** For `X = cos θ + i sin θ` with `sin θ ≠ 0` the weight multiplies the
character `U_j` by `c β (j+1)/(π β)`. -/
theorem torus_char {β : ℝ} (hβ : 0 < β) (j : ℕ) {θ : ℝ} (hθ : sin θ ≠ 0) :
    ∫ x, wt β (tor θ * x⁻¹) * cheb j (x : ℍ).re ∂haarS = lam β j * cheb j (cos θ) := by
  set b := β * sin θ with hbdef
  have hb : b ≠ 0 := mul_ne_zero hβ.ne' hθ
  set g : ℝ → ℝ := fun x => exp (β * (x * cos θ - 1)) * cheb j x with hgdef
  have hg : Continuous g := by
    simp only [hgdef]
    exact (continuous_exp.comp (continuous_const.mul
      ((continuous_id.mul continuous_const).sub continuous_const))).mul (cheb_cont j)
  have e1 : ∀ x : SU2, wt β (tor θ * x⁻¹) * cheb j (x : ℍ).re =
      (fun w : ℂ => g w.re * exp (b * w.im)) (zc x) := by
    intro x
    simp only [wt, re_mul_inv, inner_tor, hgdef, hbdef]
    have hre : (zc x).re = (x : ℍ).re := rfl
    rw [hre, mul_right_comm, ← exp_add]
    congr 2
    ring
  simp_rw [e1]
  rw [disk (fun w : ℂ => g w.re * exp (b * w.im)) ((hg.comp Complex.continuous_re).mul
    (continuous_exp.comp (continuous_const.mul Complex.continuous_im))),
    disk_slices g (fun y => exp (b * y)) hg (continuous_exp.comp (continuous_const.mul continuous_id))]
  simp_rw [exp_slice hb]
  have hcont : Continuous fun x : ℝ =>
      g x * ((exp (b * √(1 - x ^ 2)) - exp (-(b * √(1 - x ^ 2)))) / b) := by
    have hs : Continuous fun x : ℝ => √(1 - x ^ 2) :=
      (continuous_const.sub (continuous_pow 2)).sqrt
    exact hg.mul (((continuous_exp.comp (continuous_const.mul hs)).sub
      (continuous_exp.comp (continuous_const.mul hs).neg)).div_const b)
  rw [cos_subst _ hcont]
  -- the integrand on `[0, π]`
  have e2 : ∀ φ ∈ uIcc (0:ℝ) π,
      g (cos φ) * ((exp (b * √(1 - cos φ ^ 2)) - exp (-(b * √(1 - cos φ ^ 2)))) / b) * sin φ =
        b⁻¹ * (sin ((j + 1 : ℕ) * φ) * (Bessel.w β (θ - φ) - Bessel.w β (θ + φ))) := by
    intro φ hφ
    rw [uIcc_of_le pi_pos.le] at hφ
    rw [sin_sqrt hφ.1 hφ.2]
    have hc := cheb_cos j φ
    simp only [hgdef, Bessel.w, cos_sub, cos_add, hbdef]
    push_cast
    rw [← hc]
    have ea : exp (β * (cos φ * cos θ - 1)) * exp (β * sin θ * sin φ) =
        exp (β * (cos θ * cos φ + sin θ * sin φ - 1)) := by
      rw [← exp_add]; congr 1; ring
    have eb : exp (β * (cos φ * cos θ - 1)) * exp (-(β * sin θ * sin φ)) =
        exp (β * (cos θ * cos φ - sin θ * sin φ - 1)) := by
      rw [← exp_add]; congr 1; ring
    rw [← ea, ← eb]
    field_simp
  rw [intervalIntegral.integral_congr e2, intervalIntegral.integral_const_mul, odd_part]
  -- collect the constants
  have hc := cheb_cos j θ
  rw [lam, hbdef, mul_inv]
  push_cast
  rw [← hc]
  linear_combination (1 / π * β⁻¹ * cheb j (cos θ) * Bessel.c β (j + 1)) * inv_mul_cancel₀ hθ

/-- **Wilson's weight acts on the characters by the Bessel coefficients.** For every unit
quaternion `X`, averaging `exp (β (Re (X x⁻¹) - 1)) U_j (Re x)` over SU(2) gives
`c β (j+1)/(π β) · U_j (Re X)`. -/
theorem weight_char {β : ℝ} (hβ : 0 < β) (j : ℕ) (X : SU2) :
    ∫ x, wt β (X * x⁻¹) * cheb j (x : ℍ).re ∂haarS = lam β j * cheb j (X : ℍ).re := by
  -- first every torus element, by continuity in `θ`
  have hall : ∀ θ : ℝ,
      ∫ x, wt β (tor θ * x⁻¹) * cheb j (x : ℍ).re ∂haarS = lam β j * cheb j (cos θ) := by
    have hc1 : Continuous fun θ : ℝ => ∫ x, wt β (tor θ * x⁻¹) * cheb j (x : ℍ).re ∂haarS := by
      have hf : Continuous (Function.uncurry fun (θ : ℝ) (x : SU2) =>
          wt β (tor θ * x⁻¹) * cheb j (x : ℍ).re) :=
        ((wt_cont β).comp ((tor_cont.comp continuous_fst).mul continuous_snd.inv)).mul
          ((cheb_cont j).comp (Quaternion.continuous_re.comp
            (continuous_subtypeVal.comp continuous_snd)))
      simpa only [Measure.restrict_univ] using
        continuous_parametric_integral_of_continuous (μ := haarS) hf isCompact_univ
    have hc2 : Continuous fun θ : ℝ => lam β j * cheb j (cos θ) :=
      continuous_const.mul ((cheb_cont j).comp continuous_cos)
    have hd : Dense {θ : ℝ | sin θ ≠ 0} := by
      have hcount : {θ : ℝ | sin θ = 0}.Countable := by
        have e : {θ : ℝ | sin θ = 0} = Set.range fun n : ℤ => (n : ℝ) * π := by
          ext θ
          simp [Real.sin_eq_zero_iff]
        rw [e]
        exact Set.countable_range _
      exact Dense.mono (fun θ hθ => hθ) (hcount.dense_compl ℝ)
    intro θ
    exact congrFun (hc1.ext_on hd hc2 fun θ hθ => torus_char hβ j hθ) θ
  -- then reflect `X` onto the torus, fixing `1`
  set t := (X : ℍ).re with htdef
  have ht : |t| ≤ 1 := by
    rw [htdef, re_eq_inner]
    have := abs_real_inner_le_norm (X : ℍ) (1 : ℍ)
    rwa [norm_su2, norm_one, mul_one] at this
  have hcos : cos (arccos t) = t := cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2
  set Y : SU2 := tor (arccos t)
  set K : Submodule ℝ ℍ := (ℝ ∙ ((X : ℍ) - (Y : ℍ)))ᗮ
  have hX : K.reflection (X : ℍ) = (Y : ℍ) :=
    Submodule.reflection_sub (by rw [norm_su2, norm_su2])
  have h1 : K.reflection (1 : ℍ) = 1 := by
    apply Submodule.reflection_mem_subspace_eq_self
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← re_eq_inner, Quaternion.re_sub]
    show (X : ℍ).re - (qmk (cos (arccos t)) (sin (arccos t)) 0 0).re = 0
    rw [qmk_re, hcos, htdef, sub_self]
  set L : ℍ ≃ₗᵢ[ℝ] ℍ := K.reflection
  have hinv : ∀ q, L (L q) = q := K.reflection_reflection
  have e : ∀ x : SU2, wt β (X * (rot L x)⁻¹) * cheb j (rot L x : ℍ).re =
      wt β (Y * x⁻¹) * cheb j (x : ℍ).re := by
    intro x
    simp only [wt, re_mul_inv]
    have i1 : ⟪(X : ℍ), ((rot L x : SU2) : ℍ)⟫_ℝ = ⟪(Y : ℍ), (x : ℍ)⟫_ℝ := by
      show ⟪(X : ℍ), L (x : ℍ)⟫_ℝ = _
      rw [← L.inner_map_map, hinv, show L (X : ℍ) = (Y : ℍ) from hX]
    have i2 : ((rot L x : SU2) : ℍ).re = (x : ℍ).re := by
      show (L (x : ℍ)).re = _
      rw [re_eq_inner, re_eq_inner (x : ℍ), ← h1, L.inner_map_map, h1]
    rw [i1, i2]
  have hcontF : Continuous fun x : SU2 => wt β (X * x⁻¹) * cheb j (x : ℍ).re :=
    ((wt_cont β).comp (continuous_const.mul continuous_inv)).mul
      ((cheb_cont j).comp (Quaternion.continuous_re.comp continuous_subtypeVal))
  rw [← integral_rot L _ hcontF]
  simp_rw [e]
  rw [hall, hcos]

/-! ## The characters are orthonormal -/

theorem cos_int_integral (n : ℤ) :
    ∫ φ in (0:ℝ)..π, cos (n * φ) = if n = 0 then π else 0 := by
  split_ifs with h
  · simp [h]
  · have hn : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr h
    rw [intervalIntegral.integral_comp_mul_left (fun φ => cos φ) hn, integral_cos, mul_zero,
      sin_zero, sub_zero, sin_int_mul_pi, smul_zero]

theorem sin_sin_integral (j k : ℕ) :
    ∫ φ in (0:ℝ)..π, sin ((j + 1 : ℕ) * φ) * sin ((k + 1 : ℕ) * φ) =
      if j = k then π / 2 else 0 := by
  have e : ∀ φ : ℝ, sin ((j + 1 : ℕ) * φ) * sin ((k + 1 : ℕ) * φ) =
      (cos (((j : ℤ) - k : ℤ) * φ) - cos (((j : ℤ) + k + 2 : ℤ) * φ)) / 2 := by
    intro φ
    have h1 : (((j : ℤ) - k : ℤ) : ℝ) * φ = (j + 1 : ℕ) * φ - (k + 1 : ℕ) * φ := by push_cast; ring
    have h2 : (((j : ℤ) + k + 2 : ℤ) : ℝ) * φ = (j + 1 : ℕ) * φ + (k + 1 : ℕ) * φ := by
      push_cast; ring
    rw [h1, h2, cos_sub, cos_add]
    ring
  have hc : ∀ n : ℤ, IntervalIntegrable (fun φ : ℝ => cos (n * φ)) volume 0 π := fun n =>
    (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hc _) (hc _),
    cos_int_integral, cos_int_integral, ite_eq_right (show ¬((j : ℤ) + k + 2 = 0) by omega)]
  by_cases h : j = k
  · rw [ite_eq_left (show (j : ℤ) - k = 0 by omega), ite_eq_left h]
    ring
  · rw [ite_eq_right (show ¬((j : ℤ) - k = 0) by omega), ite_eq_right h]
    ring

/-- **The characters `U_j (Re q)` are orthonormal.** -/
theorem char_orth (j k : ℕ) :
    ∫ x, cheb j (x : ℍ).re * cheb k (x : ℍ).re ∂haarS = if j = k then 1 else 0 := by
  have e1 : ∀ x : SU2, cheb j (x : ℍ).re * cheb k (x : ℍ).re =
      (fun w : ℂ => (cheb j w.re * cheb k w.re) * (fun _ : ℝ => (1 : ℝ)) w.im) (zc x) := by
    intro x
    simp only [mul_one]
    rfl
  simp_rw [e1]
  have hg : Continuous fun x : ℝ => cheb j x * cheb k x := (cheb_cont j).mul (cheb_cont k)
  rw [disk (fun w : ℂ => (cheb j w.re * cheb k w.re) * (fun _ : ℝ => (1 : ℝ)) w.im)
      ((hg.comp Complex.continuous_re).mul continuous_const),
    disk_slices _ _ hg continuous_const]
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_neg_eq_add]
  have hcont : Continuous fun x : ℝ =>
      cheb j x * cheb k x * (√(1 - x ^ 2) + √(1 - x ^ 2)) :=
    hg.mul (((continuous_const.sub (continuous_pow 2)).sqrt).add
      ((continuous_const.sub (continuous_pow 2)).sqrt))
  rw [cos_subst _ hcont]
  have e2 : ∀ φ ∈ uIcc (0:ℝ) π,
      cheb j (cos φ) * cheb k (cos φ) * (√(1 - cos φ ^ 2) + √(1 - cos φ ^ 2)) * sin φ =
        2 * (sin ((j + 1 : ℕ) * φ) * sin ((k + 1 : ℕ) * φ)) := by
    intro φ hφ
    rw [uIcc_of_le pi_pos.le] at hφ
    rw [sin_sqrt hφ.1 hφ.2]
    have hj := cheb_cos j φ
    have hk := cheb_cos k φ
    push_cast
    rw [← hj, ← hk]
    ring
  rw [intervalIntegral.integral_congr e2, intervalIntegral.integral_const_mul, sin_sin_integral]
  have hπ : π ≠ 0 := pi_ne_zero
  split_ifs
  · field_simp
  · simp

/-! ## The eigenvalues -/

theorem c_one_pos {β : ℝ} (hβ : 0 < β) : 0 < Bessel.c β 1 := by
  have h := Bessel.r_one_pos hβ
  rw [Bessel.r] at h
  exact (div_pos_iff_of_pos_right (Bessel.c_zero_pos β)).mp h

theorem lam_pos {β : ℝ} (hβ : 0 < β) : 0 < lam β 0 := by
  rw [lam, zero_add]
  exact div_pos (c_one_pos hβ) (mul_pos pi_pos hβ)

/-- The normalized eigenvalues are the SU(2) coefficients `s β j` of row 7f. -/
theorem lam_ratio {β : ℝ} (hβ : 0 < β) (j : ℕ) : lam β j / lam β 0 = Bessel.s β j := by
  have hπβ : π * β ≠ 0 := (mul_pos pi_pos hβ).ne'
  rw [lam, lam, zero_add, div_div_div_cancel_right₀ hπβ, Bessel.s, Bessel.r, Bessel.r,
    div_div_div_cancel_right₀ (Bessel.c_zero_pos β).ne']

end
end Theory.EuclideanWord.SU2Haar
