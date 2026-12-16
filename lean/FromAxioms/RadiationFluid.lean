import FromAxioms.LightSheets

/-!
# Entropy carried by a radiation fluid

Use a local equilibrium equation of state p(T) = a T⁴ at zero chemical
potential, with c = k_B = 1. The entropy density is dp/dT. We contract
the entropy current and the perfect-fluid stress with the same affine
null tangent in an adapted orthonormal frame.

The two gradient assumptions below concern temperature and the frequency
measured in the fluid frame. They are sufficient local scale assumptions
on the matter profile. They do not follow from the equation of state.
-/

namespace FromAxioms.RadiationFluid
noncomputable section
open Matrix Real Set Horizon LightSheets

abbrev Four := Fin 4 → ℝ

def pressure (a T : ℝ) := a * T ^ 4
def density (a T : ℝ) := 3 * pressure a T
def entropyDensity (a T : ℝ) := 4 * a * T ^ 3

theorem pressure_derivative (a T : ℝ) :
    HasDerivAt (pressure a) (entropyDensity a T) T := by
  unfold pressure
  convert ((hasDerivAt_id' T).pow 4).const_mul a using 1
  all_goals first | rfl | (norm_num [entropyDensity]; ring)

theorem enthalpy (a T : ℝ) : density a T + pressure a T = T * entropyDensity a T := by
  unfold density pressure entropyDensity
  ring

/-- The four-velocity is given with its index lowered, so u₀ is negative. -/
def stress (a T : ℝ) (u : Four) : Form :=
  (density a T + pressure a T) • vecMulVec u u + pressure a T • eta

def current (a T : ℝ) (u : Four) : Four := entropyDensity a T • u

def rest : Four := ![-1, 0, 0, 0]

theorem stress_at_rest (a T : ℝ) :
    stress a T rest = Matrix.of (Forces.fluidStress (density a T) (density a T / 3)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stress, rest, Forces.fluidStress, vecMulVec, eta, density]

/-- Frequency in units fixed by the affine normalization of the ray. -/
def frequency (u : Four) := -(u ⬝ᵥ ray)

theorem frequency_pos {u : Four} (hu : quad eta u = -1) (hf : u 0 < 0) :
    0 < frequency u := by
  have hh : -(u 0) * u 0 + u 1 * u 1 + u 2 * u 2 + u 3 * u 3 = -1 := by
    simpa [quad, eta, mulVec, dotProduct, Fin.sum_univ_four] using hu
  simp only [frequency, ray, dotProduct, Fin.sum_univ_four]
  simp
  nlinarith [sq_nonneg (u 2), sq_nonneg (u 3)]

theorem null_energy (a T : ℝ) (u : Four) :
    quad (stress a T u) ray = T * entropyDensity a T * frequency u ^ 2 := by
  have hz : ray ⬝ᵥ (eta *ᵥ ray) = 0 := null_ray
  rw [quad, stress, enthalpy, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, hz, vecMulVec_mulVec, dotProduct_smul,
    dotProduct_comm ray u]
  change T * entropyDensity a T * ((u ⬝ᵥ ray) * (u ⬝ᵥ ray)) + pressure a T * 0 = _
  unfold frequency
  ring

theorem null_flux (a T : ℝ) (u : Four) :
    -((current a T u) ⬝ᵥ ray) = entropyDensity a T * frequency u := by
  rw [current, smul_dotProduct, smul_eq_mul, frequency, mul_neg]


/-- Along an affinely parametrized ray, u is the covariant four-velocity
in the transported frame. The temperature and velocity may both vary. -/
structure Profile where
  a : ℝ
  temp : ℝ → ℝ
  u : ℝ → Four

namespace Profile

variable (P : Profile)

def omega (t : ℝ) := frequency (P.u t)
def tensor (t : ℝ) := stress P.a (P.temp t) (P.u t)
def energy (t : ℝ) := quad (P.tensor t) ray
def flux (t : ℝ) := -(current P.a (P.temp t) (P.u t) ⬝ᵥ ray)

theorem flux_eq (t : ℝ) : P.flux t = entropyDensity P.a (P.temp t) * P.omega t :=
  null_flux _ _ _

theorem energy_eq (t : ℝ) : P.energy t = P.temp t * P.omega t * P.flux t := by
  rw [energy, tensor, null_energy, P.flux_eq, omega]
  ring

def rate (t : ℝ) :=
  12 * P.a * P.temp t ^ 2 * deriv P.temp t * P.omega t +
    entropyDensity P.a (P.temp t) * deriv P.omega t

/-- Both variations have a local scale set by temperature and the
frequency of the ray. There is no entropy or stress bound in these data. -/
structure Slow (ℏ L : ℝ) : Prop where
  coefficient : 0 < P.a
  warm : ∀ t ∈ Icc 0 L, 0 < P.temp t
  unit : ∀ t ∈ Icc 0 L, quad eta (P.u t) = -1
  future : ∀ t ∈ Icc 0 L, P.u t 0 < 0
  temp_diff : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.temp t
  velocity_diff : ∀ t ∈ Icc 0 L, DifferentiableAt ℝ P.u t
  temperature_gradient : ∀ t ∈ Ioo 0 L, ℏ * |deriv P.temp t| ≤ P.temp t ^ 2 * P.omega t
  velocity_gradient : ∀ t ∈ Ioo 0 L, ℏ * |deriv P.omega t| ≤ P.temp t * P.omega t ^ 2

variable {P} {ℏ L t : ℝ}

theorem Slow.omega_pos (h : P.Slow ℏ L) (ht : t ∈ Icc 0 L) : 0 < P.omega t :=
  frequency_pos (h.unit t ht) (h.future t ht)

theorem Slow.flux_pos (h : P.Slow ℏ L) (ht : t ∈ Icc 0 L) : 0 < P.flux t := by
  have := h.coefficient
  have ht' := h.warm t ht
  have hw := h.omega_pos ht
  rw [P.flux_eq, entropyDensity]
  positivity

theorem Slow.energy_pos (h : P.Slow ℏ L) (ht : t ∈ Icc 0 L) : 0 < P.energy t := by
  rw [P.energy_eq]
  exact mul_pos (mul_pos (h.warm t ht) (h.omega_pos ht)) (h.flux_pos ht)

theorem Slow.hasDerivAt (h : P.Slow ℏ L) (ht : t ∈ Icc 0 L) :
    HasDerivAt P.flux (P.rate t) t := by
  have hw : DifferentiableAt ℝ P.omega t := by
    have hu := hasDerivAt_pi.mp (h.velocity_diff t ht).hasDerivAt
    have he : P.omega = fun r => -(P.u r 0 + P.u r 1) := by
      funext r
      simp [omega, frequency, dotProduct, ray, Fin.sum_univ_four]
    rw [he]
    exact ((hu 0).fun_add (hu 1)).neg.differentiableAt
  have hs : HasDerivAt (fun r => entropyDensity P.a (P.temp r))
      (12 * P.a * P.temp t ^ 2 * deriv P.temp t) t := by
    have hd := ((h.temp_diff t ht).hasDerivAt.pow 3).const_mul (4 * P.a)
    convert hd using 1
    all_goals first | rfl | (norm_num; ring)
  rw [show P.flux = _ from funext P.flux_eq]
  exact hs.fun_mul hw.hasDerivAt

theorem Slow.continuous (h : P.Slow ℏ L) : ContinuousOn P.flux (Icc 0 L) :=
  fun _ ht => (h.hasDerivAt ht).continuousAt.continuousWithinAt


/-- The temperature term costs at most three times the null energy,
the velocity term at most once. The estimate controls either sign. -/
theorem Slow.absolute_rate (h : P.Slow ℏ L) (hh : 0 < ℏ) (ht : t ∈ Ioo 0 L) :
    ℏ * |P.rate t| ≤ 4 * P.energy t := by
  have ha := h.coefficient
  have hT := h.warm t (Ioo_subset_Icc_self ht)
  have hw := h.omega_pos (Ioo_subset_Icc_self ht)
  have hs : 0 ≤ entropyDensity P.a (P.temp t) := by unfold entropyDensity; positivity
  have hp : 0 ≤ 12 * P.a * P.temp t ^ 2 := by positivity
  unfold rate
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hh.le).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_pos hw, abs_mul, abs_of_nonneg hs]
  calc
    _ = (12 * P.a * P.temp t ^ 2 * P.omega t) * (ℏ * |deriv P.temp t|) +
        entropyDensity P.a (P.temp t) * (ℏ * |deriv P.omega t|) := by ring
    _ ≤ (12 * P.a * P.temp t ^ 2 * P.omega t) * (P.temp t ^ 2 * P.omega t) +
        entropyDensity P.a (P.temp t) * (P.temp t * P.omega t ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (h.temperature_gradient t ht) (mul_nonneg hp hw.le))
        (mul_le_mul_of_nonneg_left (h.velocity_gradient t ht) hs)
    _ = 4 * P.energy t := by rw [P.energy_eq, P.flux_eq, entropyDensity]; ring

theorem Slow.gradient (h : P.Slow ℏ L) (hh : 0 < ℏ) (ht : t ∈ Ioo 0 L) :
    P.rate t ≤ 2 * π / ℏ * P.energy t := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hh, mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hh.le).trans
    ((h.absolute_rate hh ht).trans (mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three])
      (h.energy_pos (Ioo_subset_Icc_self ht)).le))

end Profile
end
end FromAxioms.RadiationFluid
