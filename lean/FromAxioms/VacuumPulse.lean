import FromAxioms.VacuumSource
import FromAxioms.Vaidya

/-!
# A smooth positive mass and its exterior curvature

Use the positive-radius spherical chart with v equal to minus retarded
time. The pulse has mass M and a smooth profile supported in 0 ≤ v ≤ 1.
In particular the integration constant in the interior is zero. The
exterior mass is supplied by the integrated flux.
-/
namespace FromAxioms.VacuumPulse
noncomputable section
open Matrix Curvature Schwarzschild SphericalVacuum VacuumSource Vaidya Filter
open scoped ContDiff Topology

abbrev Point := Fin 4 → ℝ
abbrev F := SmoothFn 4

/-- A function of the null coordinate alone. -/
def along (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) : F :=
  ⟨fun x => f (x 0), hf.comp (by fun_prop : ContDiff ℝ ∞ (fun x : Point => x 0))⟩

theorem along_deriv (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    frame i (along f hf) =
      if i = 0 then along (deriv f) (contDiff_infty_iff_deriv.mp hf).2 else 0 := by
  apply Subtype.ext
  funext x
  have hd := ((hf.differentiable (by simp)) (x 0)).hasDerivAt.comp_hasFDerivAt x
    (hasFDerivAt_apply (𝕜 := ℝ) 0 x)
  rw [frame_apply, Subalgebra.coe_mul, Pi.mul_apply, smoothD_apply]
  change _ * fderiv ℝ (f ∘ fun x : Point => x 0) x _ = _
  rw [hd.fderiv]
  fin_cases i <;> simp [scale, along]

def profile : F := along Real.smoothTransition Real.smoothTransition.contDiff
def pulse : F := frame 0 profile

theorem pulse_eq : pulse = along (deriv Real.smoothTransition)
    (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2 := by
  rw [pulse, profile, along_deriv, if_pos rfl]

theorem pulse_radial : frame 1 pulse = 0 := by rw [pulse_eq, along_deriv, if_neg (by decide)]

def mass (G M : ℝ) : F := constFn (G*M) * profile
def flux (G M : ℝ) : F := constFn (G*M) * pulse
def density (M : ℝ) : F := constFn (M / (4*Real.pi)) * pulse * U^2
def phase : F := chartCoord 0 0

variable (G M H : ℝ)

theorem chart : Data frame (mass G M) (flux G M) (constFn (H^2)) R U sine cosine coshFn where
  chart := ingoing_smooth_chart _
  mass i := by
    rw [mass, Derivation.leibniz, constFn, Derivation.map_algebraMap, smul_zero, add_zero,
      smul_eq_mul, profile, along_deriv, flux, pulse_eq]
    split <;> simp [constFn]
  radial := by simp [flux, constFn, Derivation.leibniz, pulse_radial]

def lapseFn := factor (mass G M) (constFn (H^2)) R U
def metric := metricF (lapseFn G M H) R sine
def inv := inverseF (lapseFn G M H) U coshFn

theorem phase_deriv (i : Fin 4) : frame i phase = if i = 0 then 1 else 0 :=
  frame_chartCoord 0 i 0

theorem phase_square : square frame phase = beam := by
  ext i j : 2
  simp [square, phase_deriv, beam, ite_and]
  split_ifs <;> rfl

theorem lightlike : kinetic frame (inv G M H) phase = 0 := by
  simp only [kinetic, phase_square, trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp [inv, inverseF, beam]

theorem dilution : frame 1 (density M) = -(2*U*density M) := by
  have he := (ingoing_smooth_chart 0).reciprocal 1
  change frame 1 U = if (1 : Fin 4) = 1 then -U^2 else 0 at he
  rw [if_pos rfl] at he
  simp [density, constFn, Derivation.leibniz, Derivation.leibniz_pow, pulse_radial, he]
  ring

theorem flow : continuity frame (metric G M H) (inv G M H) phase (density M) := by
  have hu := (chart G M H).chart.radius_unit
  have hs := (chart G M H).chart.sine_unit
  unfold continuity metric inv lapseFn
  rw [(chart G M H).connection]
  simp only [trace, diag_apply, Matrix.mul_apply, Fin.sum_univ_four]
  simp [inverseF, covectorD, current, phase_deriv, gamma, dilution]
  linear_combination (2*U*density M)*hu + (R*U^2*density M*(sine*coshFn+1))*hs

/-- The coefficient in the curvature computation agrees with the matter
density for the same G at every point. -/
theorem normalization :
    2 * flux G M * U^2 = constFn (8 * Real.pi * G) * density M := by
  have he : 2 * constFn (G*M) = constFn (8 * Real.pi * G) * constFn (M/(4*Real.pi)) := by
    unfold constFn
    rw [← map_mul, ← map_ofNat (algebraMap ℝ F) 2, ← map_mul]
    congr 1
    field_simp
    ring
  rw [flux, density, ← mul_assoc, he]
  ring

/-- The same classical metric and fields solve the system at every bare
vacuum level b, including changes of regulator and arbitrary extra shifts. -/
theorem solution (b : ℝ) :
    Equations frame (metric G M H) (inv G M H) phase (density M)
      (3*H^2) (8*Real.pi*G) b := by
  have hi : metric G M H * inv G M H = 1 :=
    SphericalVacuum.inverse _ _ _ _ _ (chart G M H).chart.radius_unit sine_mul_coshFn
  refine ⟨metric_symmetry .., hi, lightlike G M H, flow G M H, ?_⟩
  rw [on_shell _ _ _ _ _ hi (lightlike G M H), phase_square]
  have ht := (chart G M H).einstein_tensor
  dsimp only at ht
  rw [normalization, show 3 * constFn (H^2) = constFn (3*H^2) by
    simp only [constFn, map_mul, map_ofNat], mul_smul (constFn (8 * Real.pi * G))] at ht
  simp only [constFn, algebraMap_smul] at ht
  exact ht

/-- A point with actual radius r in the smooth chart. -/
def atRadius (v r : ℝ) : Point := ![v, Real.log r, 0, 0]

theorem density_value (v r : ℝ) (hr : 0 < r) :
    (density M).val (atRadius v r) = M / (4*Real.pi) * deriv Real.smoothTransition v * r⁻¹^2 := by
  simp [density, constFn, pulse_eq, along, U, AntiDeSitter.expCoord, atRadius,
    Real.exp_neg, Real.exp_log hr]

theorem positive {M : ℝ} (hM : 0 < M) (x : Point) : 0 ≤ (density M).val x := by
  rw [density, pulse_eq]
  change 0 ≤ M / (4*Real.pi) * deriv Real.smoothTransition (x 0) * U.val x ^ 2
  have : 0 ≤ deriv Real.smoothTransition (x 0) := Real.smoothTransition.monotone.deriv_nonneg
  positivity

theorem supported (x : Point) (hx : x 0 < 0 ∨ 1 < x 0) : (density M).val x = 0 := by
  have hd : deriv Real.smoothTransition (x 0) = 0 := by
    rcases hx with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 (x 0)] fun _ => 0 :=
        (gt_mem_nhds h).mono fun _ hy => Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
      rw [he.deriv_eq, deriv_const']
    · have he : Real.smoothTransition =ᶠ[𝓝 (x 0)] fun _ => 1 :=
        (lt_mem_nhds h).mono fun _ hy => Real.smoothTransition.one_of_one_le (le_of_lt hy)
      rw [he.deriv_eq, deriv_const']
  simp [density, pulse_eq, along, hd]

/-- Total energy crossing each sphere. -/
theorem total_mass (r : ℝ) (hr : 0 < r) :
    (∫ v in (0 : ℝ)..1, 4 * Real.pi * r^2 * (density M).val (atRadius v r)) = M := by
  have eq (v : ℝ) : 4 * Real.pi * r^2 * (density M).val (atRadius v r) =
      M * deriv Real.smoothTransition v := by
    rw [density_value M v r hr]
    field_simp
  have hs : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  simp_rw [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hs.differentiable (by simp) x)
    ((hs.continuous_deriv (by simp)).intervalIntegrable _ _)]
  simp

def sectional (g h : Tensor F) (x : Point) : ℝ :=
  (curvature frame (leviCivita frame g h) 2 3 2 3).val x / (g 3 3).val x

theorem curvature_value (v r : ℝ) (hr : 0 < r) :
    sectional (metric G M H) (inv G M H) (atRadius v r) =
      H^2 + 2*G*M*Real.smoothTransition v / r^3 := by
  unfold sectional metric inv lapseFn
  rw [(chart G M H).angular]
  rw [show (2 : F) = constFn 2 from (map_ofNat _ 2).symm]
  simp [metricF, constFn, mass, profile, along, U, R, AntiDeSitter.expCoord,
    atRadius, sine, Real.exp_neg, Real.exp_log hr]
  field_simp

end
end FromAxioms.VacuumPulse
