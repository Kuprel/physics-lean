import math.SpatialScattering
import math.ScatteringLimit

/-!
# The classical source functional

For a scalar profile b the functional is the exponential of −i times
the integral of J b. Choose all comparison constants from the test and
the limiting profile. They are independent of the Hilbert spaces and
of the rank.
-/
namespace Theory.SpatialSource
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology ScatteringResponse

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]

def phase (J : Source X) (b : X → ℂ) := Complex.exp (-Complex.I * ∫ t, smear J b t)

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem phase_at {J : Source X} {R : ℝ} (hr : 0 < R) (h : Covers J R) (b : X → ℂ) :
    phase J b = factor (smear J b) (-R) R := by
  rw [phase, factor, intervalIntegral.integral_of_le (by linarith),
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro t ht
  exact smear_off J b h t (le_of_not_gt (fun hu =>
    ht ⟨(abs_lt.mp hu).1, (abs_lt.mp hu).2.le⟩))

structure Bounds (J : Source X) (b : X → ℂ) (g : X → ℝ) where
  R : ℝ
  C : ℝ
  D : ℝ
  L : ℝ
  pos : 0 < R
  off : Covers J R
  nonneg : 0 ≤ L
  size : ∀ t ∈ Icc (-R) R, cost J (fun _ => 1) t ≤ C
  scalar : ∀ t ∈ Icc (-R) R, ‖factor (smear J b) (-R) t‖ ≤ D
  error : ∀ t ∈ Icc (-R) R, cost J g t ≤ L

variable {J : Source X} {b : X → ℂ} {g : X → ℝ}

theorem bounds (J : Source X) (hb : Continuous b) (hg : Continuous g) :
    Nonempty (Bounds J b g) := by
  obtain ⟨r,hr,off⟩ := covered J
  have hk := isCompact_Icc (a := -r) (b := r)
  obtain ⟨c,hc⟩ := hk.exists_bound_of_continuousOn (cost_cont J (continuous_const (y := 1))).continuousOn
  obtain ⟨d,hd⟩ := hk.exists_bound_of_continuousOn (factor_cont (smear_cont J hb) (-r)).continuousOn
  obtain ⟨l,hl⟩ := hk.exists_bound_of_continuousOn (cost_cont J hg).continuousOn
  exact ⟨⟨r,c,d,|l|,hr,off,abs_nonneg _,fun t ht => (Real.le_norm_self _).trans (hc t ht),hd,
    fun t ht => (Real.le_norm_self _).trans ((hl t ht).trans (le_abs_self _))⟩⟩

namespace Bounds
variable (k : Bounds J b g)
def bound (a : ℝ) := gronwallBound 0 k.C (k.D * (k.L * a)) (k.R - -k.R)

omit [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)] in
theorem vanishes {e : ℕ → ℝ} (h : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => k.bound (e n)) atTop (𝓝 0) := by
  have a := (h.const_mul k.L).const_mul k.D
  rw [mul_zero, mul_zero] at a
  have r := ((gronwallBound_continuous_ε 0 k.C (k.R - -k.R)).tendsto 0).comp a
  rw [gronwallBound_ε0_δ0] at r
  exact r

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : Stone.Flow H} {A : X → H →L[ℂ] H} {v : H} {a : ℝ}

theorem estimate (hb : Continuous b) (hg : Continuous g) (ha : Continuous A)
    (h : ∀ x, ‖A x‖ ≤ 1) (hx : ∀ t, F.U t v = v) (hn : 0 ≤ a)
    (he : ∀ x, ‖A x v - b x • v‖ ≤ g x * a) :
    ‖out F (smear J A) v - phase J b • v‖ ≤ k.bound a := by
  rw [at_radius F _ (smear_regular J ha) (smear_off J A k.off), evolve, phase_at k.pos k.off]
  apply close_to_scalar hx (smear_regular J ha) (smear_cont J hb) (by linarith [k.pos])
    (mul_nonneg k.nonneg hn) (fun t ht => (smear_bound J h t).trans (k.size t ht)) k.scalar
  exact fun t ht => (smear_error J ha hb hg he t).trans
    (mul_le_mul_of_nonneg_right (k.error t ht) hn)

end Bounds
end
end Theory.SpatialSource
