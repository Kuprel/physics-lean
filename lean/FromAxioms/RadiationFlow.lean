import FromAxioms.Bekenstein

/-!
# Radiation on a light sheet

Write a = 4 times the Stefan coefficient divided by 3. At zero chemical
potential the radiation equation of state gives entropy density a T³ and
enthalpy a T⁴. The null projection ω is the frequency in the rest frame.
We bound the temperature and frequency gradients separately. Local equilibrium
alone supplies neither those scale bounds nor the initial contraction.

The example uses the curvature of Bekenstein.modelBeam with different initial
data. Only the null projection of its stress is matched to the gas.
-/
namespace FromAxioms.RadiationFlow
open Real Set Matrix LightSheets Raychaudhuri Bekenstein
noncomputable section

def flux (a : ℝ) (T ω : ℝ → ℝ) (x : ℝ) := a * T x ^ 3 * ω x
def energy (a : ℝ) (T ω : ℝ → ℝ) (x : ℝ) := a * T x ^ 4 * ω x ^ 2

theorem gradient {a ℏ x t w : ℝ} {T ω : ℝ → ℝ}
    (ha : 0 ≤ a) (_hh : 0 < ℏ) (ht : 0 ≤ T x) (hw : 0 ≤ ω x)
    (dT : HasDerivAt T t x) (dω : HasDerivAt ω w x)
    (slowT : |t| ≤ π / (2 * ℏ) * T x ^ 2 * ω x)
    (slowω : |w| ≤ π / (2 * ℏ) * T x * ω x ^ 2) :
    HasDerivAt (flux a T ω) (a * (3 * T x ^ 2 * t) * ω x + a * T x ^ 3 * w) x ∧
      |deriv (flux a T ω) x| ≤ 2 * π / ℏ * energy a T ω x := by
  have d := (((dT.pow 3).const_mul a).mul dω)
  norm_num at d
  refine ⟨d, ?_⟩
  change HasDerivAt (flux a T ω) _ x at d
  rw [d.deriv]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul, abs_of_nonneg ha, abs_of_nonneg ht, abs_of_nonneg hw, abs_pow,
    abs_of_pos (show (0 : ℝ) < 3 by norm_num)]
  have h₁ := mul_le_mul_of_nonneg_left slowT (show 0 ≤ a * 3 * T x ^ 2 * ω x by positivity)
  have h₂ := mul_le_mul_of_nonneg_left slowω (show 0 ≤ a * T x ^ 3 by positivity)
  unfold energy
  convert add_le_add h₁ h₂ using 1 <;> ring

/-- In this model the initial condition selects the permissible expansion.
A parallel initial screen with positive incoming flux cannot satisfy it. -/
theorem initial_iff {G ℏ : ℝ} (hG : 0 < G) (hh : 0 < ℏ) (s θ : ℝ) :
    s ≤ -θ / (4 * (G * ℏ)) ↔ θ ≤ -4 * (G * ℏ) * s := by
  rw [le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

/-- At T = ω = ℏ = 1 the projected energy and entropy flux are equal. -/
def incoming (G : ℝ) : Beam where
  J x := (cos x - sin x) • (1 : Screen)
  V x := (-sin x - cos x) • (1 : Screen)
  R := (modelBeam G 1).R
  T := (modelBeam G 1).T
  s := flux ((8 * π * G)⁻¹ * 2) (fun _ => 1) (fun _ => 1)
  ds _ := 0

theorem projection (G x : ℝ) :
    (incoming G).energy x = energy ((8 * π * G)⁻¹ * 2) (fun _ => 1) (fun _ => 1) x := by
  simp only [energy, one_pow, mul_one]
  exact model_energy G 1 x

theorem positive_cut {G : ℝ} (hG : 0 < G) :
    0 < (incoming G).s 0 ∧ expansion (incoming G).J (incoming G).V 0 = -2 ∧
    (incoming G).Conditions G 1 (1 / 2) := by
  have hθ : expansion (incoming G).J (incoming G).V 0 = -2 := by
    simp [expansion, deformation, incoming]
  have h := model_evolution hG one_pos (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  refine ⟨by simp only [incoming, flux]; positivity, hθ, ⟨?_, ?_⟩⟩
  · refine ⟨h.length, h.riemann, h.einstein, fun x _ => ⟨?_, ?_⟩,
      fun x hx => ?_, ?_, ?_, fun x _ => ?_, fun x _ => ?_⟩
    · rw [hasDerivAt_matrix_iff]
      intro i j
      simp only [incoming, Matrix.smul_apply, smul_eq_mul]
      exact ((hasDerivAt_cos x).sub (hasDerivAt_sin x)).mul_const _
    · change HasDerivAt _ (-(tidal modelRiemann * ((cos x - sin x) • (1 : Screen)))) x
      rw [Bekenstein.model_tidal, one_mul, ← neg_smul, hasDerivAt_matrix_iff]
      intro i j
      simp only [incoming, Matrix.smul_apply, smul_eq_mul]
      rw [show -(cos x - sin x) = -cos x - -sin x by ring]
      exact ((hasDerivAt_sin x).neg.sub (hasDerivAt_cos x)).mul_const _
    · have hp : 0 < cos x - sin x := by
        nlinarith [one_sub_sq_div_two_le_cos (x := x), sin_le hx.1, hx.1, hx.2]
      simp only [Beam.area, incoming, det_smul, det_one, Fintype.card_fin, mul_one]
      positivity
    · simp [deformation, incoming, Matrix.IsSymm]
    · exact continuousOn_const
    · exact hasDerivAt_const x _
    · rw [projection]
      simp only [incoming, energy]
      positivity
  · rw [hθ]
    simp only [incoming, flux, one_pow, mul_one]
    field_simp
    linarith [pi_gt_three]

open Filter Topology

/-- For smooth flux and area at the initial cut, the starting condition is
necessary even if the entropy bound is known only for short sheets. -/
theorem short_sheets {B : Beam} {G ℏ L : ℝ} (H : B.Evolution G ℏ L) (hL : 0 < L)
    (hc : Continuous (fun x => B.s x * B.area x)) (hG : 0 < G) (hh : 0 < ℏ) :
    B.Conditions G ℏ L ↔
      ∀ᶠ t in 𝓝[>] (0:ℝ), B.entropy t ≤ (B.area 0 - B.area t) / (4 * (G * ℏ)) := by
  constructor
  · intro K
    filter_upwards [Ioo_mem_nhdsGT hL] with t ht
    exact K.before_cut hG hh ⟨ht.1.le, ht.2⟩
  intro h
  have hp := H.regular 0 ⟨le_rfl,hL⟩
  have ha : HasDerivAt B.area (expansion B.J B.V 0 * B.area 0) 0 :=
    area_rate _ _ _ (H.deviation 0 ⟨le_rfl,hL.le⟩).velocity hp.ne'
  have hs : HasDerivAt B.entropy (B.s 0 * B.area 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hd := ((ha.const_sub (B.area 0)).div_const (4 * (G * ℏ))).tendsto_slope_zero_right
  refine ⟨H, (mul_le_mul_iff_left₀ hp).mp ?_⟩
  rw [div_mul_eq_mul_div, neg_mul]
  apply le_of_tendsto_of_tendsto hs.tendsto_slope_zero_right hd
  filter_upwards [h, self_mem_nhdsWithin] with t ht hpos
  have he : B.entropy 0 = 0 := by simp [Beam.entropy]
  simp only [zero_add, he, sub_self, zero_div, sub_zero, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (le_of_lt hpos))

end
end FromAxioms.RadiationFlow
