import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# A conditional mass-loss law during slow evaporation

Insert a massless scalar greybody spectrum into the angular sum in
ScalarLuminosity.luminosity. Assume the transmission probability depends
on G M ω, and the stated frequency and angular integrals converge.
The energy balance assumption bounds the relative error of using this
fixed-mass power in a slowly evolving geometry. All estimates are local
to an interval of positive mass. Nothing here extrapolates to the endpoint.
-/

namespace EvaporationFlux
open MeasureTheory Set
noncomputable section

variable (Γ : ℕ → ℝ → ℝ)

/-- Dimensionless energy spectrum, with x = G M ω. -/
def profile (l : ℕ) (x : ℝ) :=
  x * (Γ l x / (Real.exp (8 * Real.pi * x) - 1))

def energy (ℏ s : ℝ) (l : ℕ) (ω : ℝ) :=
  ℏ * ω * (Γ l (s * ω) / (Real.exp (8 * Real.pi * (s * ω)) - 1))

def mode (f : ℕ → ℝ → ℝ) (l : ℕ) :=
  (2 * (l : ℝ) + 1) * (∫ x in Ioi (0 : ℝ), f l x) / (2 * Real.pi)

def scaled (ℏ s : ℝ) (f : ℕ → ℝ → ℝ) (l : ℕ) (ω : ℝ) :=
  ℏ / s * f l (s * ω)

/-- The same scaling works for a general integrable error envelope. -/
theorem scaled_power (f : ℕ → ℝ → ℝ) {κ ℏ s : ℝ} (hs : 0 < s)
    (hi : ∀ l, IntegrableOn (f l) (Ioi 0))
    (hk : HasSum (mode f) κ) :
    (∀ l, IntegrableOn (scaled ℏ s f l) (Ioi 0)) ∧
      HasSum (mode (scaled ℏ s f)) (ℏ / s ^ 2 * κ) := by
  constructor
  · intro l
    unfold scaled
    have h := (integrableOn_Ioi_comp_mul_left_iff (f l) 0 hs).2
      (by simpa using hi l)
    exact h.const_mul _
  · have hmode : mode (scaled ℏ s f) = fun l => ℏ / s ^ 2 * mode f l := by
      funext l
      unfold mode scaled
      rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ hs, mul_zero, smul_eq_mul]
      ring
    rw [hmode]
    exact hk.mul_left _

/-- Both the frequency integral and the angular sum scale with the same
dimensionless coefficient. The hypotheses exclude divergent integrals. -/
theorem power {κ ℏ s : ℝ} (hs : 0 < s)
    (hi : ∀ l, IntegrableOn (profile Γ l) (Ioi 0))
    (hk : HasSum (mode (profile Γ)) κ) :
    (∀ l, IntegrableOn (energy Γ ℏ s l) (Ioi 0)) ∧
      HasSum (mode (energy Γ ℏ s)) (ℏ / s ^ 2 * κ) := by
  have e (l : ℕ) : energy Γ ℏ s l = fun ω => ℏ / s * profile Γ l (s * ω) := by
    funext ω
    unfold energy profile
    rw [← mul_assoc (ℏ / s), ← mul_assoc (ℏ / s), div_mul_cancel₀ _ hs.ne']
  rw [show energy Γ ℏ s = scaled ℏ s (profile Γ) from funext e]
  exact scaled_power _ hs hi hk

/-- On an interval where the mass stays positive, propagate a relative
power error ε to a bound on the change in the cube of the mass. -/
theorem mass_change {κ ℏ G a b ε : ℝ} {M P δ : ℝ → ℝ}
    (hg : 0 < G) (hab : a < b)
    (hi : ∀ l, IntegrableOn (profile Γ l) (Ioi 0))
    (hk : HasSum (mode (profile Γ)) κ)
    (hm : ContinuousOn M (Icc a b))
    (hpos : ∀ t ∈ Ioo a b, 0 < M t)
    (hp : ∀ t ∈ Ioo a b, HasSum (mode (energy Γ ℏ (G * M t))) (P t))
    (balance : ∀ t ∈ Ioo a b, HasDerivAt M (-P t * (1 + δ t)) t)
    (herr : ∀ t ∈ Ioo a b, |δ t| ≤ ε) :
    let A := ℏ * κ / G ^ 2
    |M b ^ 3 - M a ^ 3 + 3 * A * (b - a)| ≤ 3 * |A| * ε * (b - a) := by
  intro A
  have deriv (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (fun u => M u ^ 3) (-3 * A * (1 + δ t)) t := by
    have ht' := hpos t ht
    have eq := (hp t ht).unique (power Γ (mul_pos hg ht') hi hk).2
    have h := (balance t ht).pow 3
    rw [eq] at h
    convert! h using 1
    norm_num
    unfold A
    field_simp
  obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_slope (fun u => M u ^ 3)
    (fun t => -3 * A * (1 + δ t)) hab (hm.pow 3) deriv
  have he : M b ^ 3 - M a ^ 3 = -3 * A * (1 + δ c) * (b - a) :=
    ((eq_div_iff (sub_ne_zero.mpr hab.ne')).mp h).symm
  rw [he, show -3 * A * (1 + δ c) * (b - a) + 3 * A * (b - a) =
    -(3 * A * δ c * (b - a)) by ring, abs_neg, abs_mul, abs_mul, abs_mul,
    abs_of_pos (sub_pos.mpr hab), abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (herr c hc) (by positivity))
    (sub_nonneg.mpr hab.le)

end
end EvaporationFlux
