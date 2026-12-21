import math.GaussianStringThermal
import math.UnsolvedTargets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Free Gaussian string IV: a satisfiability witness for `confiningStringForce`

**What this is.** A satisfiability witness for the target
`UnsolvedTargets.confiningStringForce`: an explicit family of Wilson-loop amplitudes, those of a
free (Gaussian) effective string, for which the static force has exactly the confining form
`F(R) = σ + π/(12 R²)` with the exact order of limits demanded by the target. It shows the target
is consistent and not vacuous. It says **nothing** about SU(3) Yang–Mills theory or any other
gauge theory: no gauge field appears anywhere, and the amplitudes below are put in by hand.

**The model.** At lattice spacing `1/d`, `d = k + 1`, a string with `r` links between two fixed
ends (separation `r/d`) has `r - 1` interior sites, two transverse Gaussian components, and
normal-mode frequencies `ω(r, j) = 2 sin(π j/(2r))`, `1 ≤ j ≤ r - 1` (`freq`), in lattice units.
Time is continuous (Hamiltonian form); `t` is the time extent in lattice units. The world sheet
is pinned on the whole boundary of the `r × t` rectangle, so each normal mode, held at zero
displacement at Euclidean times `0` and `t`, contributes for both components together the
position-space kernel `⟨x=0| e^{-t H_ω} |x=0⟩² = ω/(2π sinh(t ω))`. The factor `1/π` per mode
does not depend on `t` and cancels in the force; it is dropped. The amplitude is

  `W(r, t) = exp(-σ₀ r t) · ∏_{j=1}^{r-1} ω(r, j)/(2 sinh(t ω(r, j)))`   (`loop`),

with bare tension `σ₀ = σ/d² - 4/π` (`bareTension`): the counterterm `-4/π` cancels the linear
divergence of the zero-point energy. All excited states are kept.

**Results.** For every real `σ` and natural `R ≥ 1` (`staticForce_gaussian`, `staticForce_iff`):

* the target's `staticForce` of the model at separation `R` equals `σ + π/(12 R²)`, and no other
  value. On the way (`tendsto_force`), at fixed time extent `T ≥ 1` the continuum limit `d → ∞`
  of the force is `σ + π/(12 R²) + thermalLimit R T`, where `thermalLimit R T > 0`
  (`thermalLimit_pos`) is the excited-state contribution; it disappears only as `T → ∞`.

For every `σ > 0` (`confiningStringForce_gaussian`): `confiningStringForce` holds for the
one-element family `fun _ : Unit => gaussianLoops σ`, with string tension `σ` and Lüscher
coefficient `π/12 = π (D - 2)/24` for `D - 2 = 2` transverse dimensions (Lüscher 1981;
Lüscher–Symanzik–Weisz 1980).

**Not proved / not claimed.** Nothing about Yang–Mills theory, confinement in any gauge theory,
or the existence of a string description of any gauge theory. The amplitudes do not depend on
the target's volume index `v`.
-/

namespace Theory.GaussianString
noncomputable section
set_option autoImplicit false

open Real Filter Topology Finset

/-! ## The model -/

/-- Bare string tension `σ₀(k) = σ/d² - 4/π` at lattice spacing `1/d`, `d = k + 1`. The
counterterm `-4/π` removes the linear divergence `4/π` of `E₀(r + 1) - E₀(r)`. -/
def bareTension (σ : ℝ) (k : ℕ) : ℝ := σ / ((k : ℝ) + 1) ^ 2 - 4 / π

/-- Wilson-loop amplitude of the free lattice string with `r` links over Euclidean time `t` at
lattice spacing `1/(k + 1)`: `exp(-σ₀ r t) · ∏_{j=1}^{r-1} ω(r, j)/(2 sinh(t ω(r, j)))`. -/
def loop (σ : ℝ) (k r t : ℕ) : ℝ :=
  exp (-(bareTension σ k * r * t)) * ∏ j ∈ Ico 1 r, freq r j / (2 * sinh (t * freq r j))

/-- The free Gaussian string as an `UnsolvedTargets.Infrared.Loops` family: denominator
`d = k + 1`, amplitudes `loop σ k r t`, independent of the volume index. -/
def gaussianLoops (σ : ℝ) : UnsolvedTargets.Infrared.Loops where
  denominator k := k + 1
  W _ k r t := loop σ k r t

/-! ## The logarithm of the amplitude -/

theorem log_two_sinh {x : ℝ} (hx : 0 < x) : log (2 * sinh x) = x + thermal x := by
  have h1 : exp x * exp (-2 * x) = exp (-x) := by
    rw [← exp_add]
    congr 1
    ring
  have h : 2 * sinh x = exp x * (1 - exp (-2 * x)) := by
    rw [sinh_eq]
    linear_combination h1
  unfold thermal
  rw [h, log_mul (exp_pos x).ne' (one_sub_exp_pos hx).ne', log_exp]

theorem loop_factor_pos {r t j : ℕ} (ht : 1 ≤ t) (hj : j ∈ Ico 1 r) :
    0 < freq r j / (2 * sinh ((t : ℝ) * freq r j)) := by
  rw [mem_Ico] at hj
  have hω := freq_pos hj.1 hj.2
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hs : 0 < sinh ((t:ℝ) * freq r j) := sinh_pos_iff.mpr (mul_pos ht' hω)
  positivity

theorem loop_pos (σ : ℝ) (k : ℕ) {r t : ℕ} (ht : 1 ≤ t) : 0 < loop σ k r t := by
  unfold loop
  exact mul_pos (exp_pos _) (prod_pos fun j hj => loop_factor_pos ht hj)

/-- `log W(r, t) = -t (σ₀ r + E₀(r)) + ∑ⱼ log ω(r, j) - thermalSum r t`. -/
theorem log_loop (σ : ℝ) (k : ℕ) {r t : ℕ} (ht : 1 ≤ t) :
    log (loop σ k r t) = -(t : ℝ) * (bareTension σ k * r + zeroPoint r) +
      ∑ j ∈ Ico 1 r, log (freq r j) - thermalSum r t := by
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hprod : 0 < ∏ j ∈ Ico 1 r, freq r j / (2 * sinh ((t : ℝ) * freq r j)) :=
    prod_pos fun j hj => loop_factor_pos ht hj
  have hlogprod : log (∏ j ∈ Ico 1 r, freq r j / (2 * sinh ((t : ℝ) * freq r j))) =
      ∑ j ∈ Ico 1 r, log (freq r j / (2 * sinh ((t : ℝ) * freq r j))) :=
    log_prod fun j hj => (loop_factor_pos ht hj).ne'
  have hterm : ∀ j ∈ Ico 1 r, log (freq r j / (2 * sinh ((t : ℝ) * freq r j))) =
      log (freq r j) - (t : ℝ) * freq r j - thermal ((t : ℝ) * freq r j) := by
    intro j hj
    rw [mem_Ico] at hj
    have hω := freq_pos hj.1 hj.2
    have hs : 0 < sinh ((t:ℝ) * freq r j) := sinh_pos_iff.mpr (mul_pos ht' hω)
    rw [log_div hω.ne' (by positivity), log_two_sinh (mul_pos ht' hω)]
    ring
  unfold loop
  rw [log_mul (exp_pos _).ne' hprod.ne', log_exp, hlogprod, sum_congr rfl hterm,
    sum_sub_distrib, sum_sub_distrib, ← mul_sum]
  unfold thermalSum zeroPoint
  ring

/-- The logarithm of the Creutz-type ratio of four amplitudes. -/
theorem log_ratio (σ : ℝ) (k : ℕ) {r t : ℕ} (hr : 1 ≤ r) (ht : 1 ≤ t) :
    log (loop σ k (r + 1) t * loop σ k r (t + 1) / (loop σ k r t * loop σ k (r + 1) (t + 1))) =
      bareTension σ k + cot (π / (4 * ((r : ℝ) + 1))) - cot (π / (4 * (r : ℝ))) +
        (thermalSum (r + 1) (t + 1) - thermalSum (r + 1) t - thermalSum r (t + 1) +
          thermalSum r t) := by
  have ht1 : 1 ≤ t + 1 := by omega
  have p1 := loop_pos σ k (r := r + 1) ht
  have p2 := loop_pos σ k (r := r) ht1
  have p3 := loop_pos σ k (r := r) ht
  have p4 := loop_pos σ k (r := r + 1) ht1
  rw [log_div (mul_pos p1 p2).ne' (mul_pos p3 p4).ne', log_mul p1.ne' p2.ne',
    log_mul p3.ne' p4.ne', log_loop σ k (r := r + 1) ht, log_loop σ k (r := r) ht1,
    log_loop σ k (r := r) ht, log_loop σ k (r := r + 1) ht1, zeroPoint_eq hr,
    zeroPoint_eq (by omega : 1 ≤ r + 1)]
  push_cast
  ring

/-! ## The force -/

/-- The force of the model splits into the tension, the zero-temperature part and the
excited-state part. -/
theorem force_eq (σ : ℝ) {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (v k : ℕ) :
    (gaussianLoops σ).force R T v k =
      σ + zeroTemp R ((k + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) ^ 2 * thermalDiff R T (k + 1) := by
  have hr : 1 ≤ R * (k + 1) := by nlinarith
  have ht : 1 ≤ T * (k + 1) := by nlinarith
  have hk : (0:ℝ) < (k:ℝ) + 1 := by positivity
  simp only [UnsolvedTargets.Infrared.Loops.force, gaussianLoops, add_zero]
  rw [log_ratio σ k hr ht]
  unfold zeroTemp bareTension thermalDiff
  push_cast
  field

theorem positive_gaussian (σ : ℝ) {T : ℕ} (hT : 1 ≤ T) (R v k : ℕ) :
    (gaussianLoops σ).positive R T v k := by
  intro i j _ _
  show 0 < loop σ k (R * (k + 1) + i) (T * (k + 1) + j)
  have h : 1 ≤ T * (k + 1) + j := le_trans (by nlinarith) (Nat.le_add_right _ _)
  exact loop_pos σ k h

/-- **Continuum limit at fixed time extent.** For `R, T ≥ 1` the force converges, as the lattice
spacing `1/(k + 1)` goes to zero, to `σ + π/(12 R²) + thermalLimit R T`. -/
theorem tendsto_force (σ : ℝ) {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) (v : ℕ) :
    Tendsto (fun k => (gaussianLoops σ).force R T v k) atTop
      (𝓝 (σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T)) := by
  have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h1 := (tendsto_zeroTemp hR').comp (tendsto_add_atTop_nat 1)
  have h2 := (tendsto_thermalDiff hR hT).comp (tendsto_add_atTop_nat 1)
  have h := ((tendsto_const_nhds : Tendsto (fun _ : ℕ => σ) atTop (𝓝 σ)).add h1).add h2
  exact h.congr fun k => (force_eq σ hR hT v k).symm

/-- **The static force of the free string.** For every real `σ` and `R ≥ 1`, the target's
iterated limit (cutoff `k → ∞` at fixed period `v`, then infinite volume `v → ∞`, then time
extent `T → ∞`) gives `σ + π/(12 R²)`. The amplitudes do not depend on `v`. -/
theorem staticForce_gaussian (σ : ℝ) {R : ℕ} (hR : 0 < R) :
    (gaussianLoops σ).staticForce R (σ + π / (12 * (R : ℝ) ^ 2)) := by
  have hR1 : 1 ≤ R := hR
  refine ⟨fun T => σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with T hT
    refine ⟨Eventually.of_forall fun v => Eventually.of_forall fun k =>
      positive_gaussian σ hT R v k, ?_⟩
    exact ⟨fun _ => σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T,
      Eventually.of_forall fun v => tendsto_force σ hR1 hT v, tendsto_const_nhds⟩
  · have h := (tendsto_thermalLimit hR1).const_add (σ + π / (12 * (R : ℝ) ^ 2))
    rwa [add_zero] at h

/-- The static force of the model is unique: any `z` with `staticForce R z` equals
`σ + π/(12 R²)`. -/
theorem staticForce_unique (σ : ℝ) {R : ℕ} (hR : 0 < R) {z : ℝ}
    (h : (gaussianLoops σ).staticForce R z) : z = σ + π / (12 * (R : ℝ) ^ 2) := by
  have hR1 : 1 ≤ R := hR
  obtain ⟨f, hf, hfz⟩ := h
  have hfT : ∀ᶠ T in atTop, f T = σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T := by
    filter_upwards [hf, eventually_ge_atTop 1] with T hT hT1
    obtain ⟨-, b, hb, hbf⟩ := hT
    have hbv : ∀ᶠ v in atTop, b v = σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T := by
      filter_upwards [hb] with v hv
      exact tendsto_nhds_unique hv (tendsto_force σ hR1 hT1 v)
    have hb' : Tendsto b atTop (𝓝 (σ + π / (12 * (R : ℝ) ^ 2) + thermalLimit R T)) :=
      tendsto_const_nhds.congr' (EventuallyEq.symm hbv)
    exact tendsto_nhds_unique hbf hb'
  have hlim := (tendsto_thermalLimit hR1).const_add (σ + π / (12 * (R : ℝ) ^ 2))
  rw [add_zero] at hlim
  exact tendsto_nhds_unique hfz (hlim.congr' (EventuallyEq.symm hfT))

/-- **Exact static force.** For every real `σ` and `R ≥ 1`:
`staticForce R z ↔ z = σ + π/(12 R²)`. -/
theorem staticForce_iff (σ : ℝ) {R : ℕ} (hR : 0 < R) (z : ℝ) :
    (gaussianLoops σ).staticForce R z ↔ z = σ + π / (12 * (R : ℝ) ^ 2) :=
  ⟨staticForce_unique σ hR, fun h => h ▸ staticForce_gaussian σ hR⟩

/-- **Satisfiability witness.** For every `σ > 0`, the free Gaussian string satisfies
`UnsolvedTargets.confiningStringForce` with tension `σ` and Lüscher coefficient `π/12`.
This is a statement about a hand-built free string model; it says nothing about SU(3)
Yang–Mills theory. -/
theorem confiningStringForce_gaussian {σ : ℝ} (hσ : 0 < σ) :
    UnsolvedTargets.confiningStringForce (fun _ : Unit => gaussianLoops σ) := by
  refine ⟨(), tendsto_add_atTop_nat 1, fun R => σ + π / (12 * (R : ℝ) ^ 2),
    fun R hR => staticForce_gaussian σ hR, σ, hσ, ?_, ?_⟩
  · show Tendsto (fun R : ℕ => σ + π / (12 * (R : ℝ) ^ 2)) atTop (𝓝 σ)
    apply tendsto_of_abs_sub_le (C := π / 12)
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR' : (1:ℝ) ≤ R := by exact_mod_cast hR
    have hR0 : (R:ℝ) ≠ 0 := by positivity
    have e : σ + π / (12 * (R:ℝ) ^ 2) - σ = π / 12 / R / R := by field
    rw [e, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) hR'
  · show Tendsto (fun R : ℕ => (R : ℝ) ^ 2 * (σ + π / (12 * (R : ℝ) ^ 2) - σ)) atTop
      (𝓝 (π / 12))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR0 : (R:ℝ) ≠ 0 := by positivity
    field

end
end Theory.GaussianString
