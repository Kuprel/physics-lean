import Mathlib
import math.Irreducible

/-!
# The sign and small-area limit of the free-field null entropy variation

This is the last part of the argument of Bousso, Fisher, Koeller,
Leichenauer and Wall, arXiv:1509.02542, equations (3.19) and (4.61)–(4.63).
The replica computation giving the kernel is an input. We use a centered
angular coordinate, absorb external normalizations into the smearings,
and allow a positive radial measure. Zero modular frequency is included.
-/
namespace Theory.NullEntropy
open MeasureTheory Real Set Filter Topology Asymptotics
open scoped ComplexConjugate
noncomputable section

def thermal (x : ℝ) := if x = 0 then 1/π else x / sinh (π*x)

theorem removable : Tendsto (fun x => x / sinh (π*x)) (𝓝[≠] 0) (𝓝 (1/π)) := by
  have h : HasDerivAt (fun t : ℝ => sinh (π*t)) π 0 := by
    simpa using! (Real.hasDerivAt_sinh (π*0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_mul π)
  have he := h.tendsto_slope.inv₀ pi_pos.ne'
  simpa only [slope_def_field,mul_zero,sinh_zero,sub_zero,inv_div,one_div] using he

theorem thermal_pos (x : ℝ) : 0 < thermal x := by
  unfold thermal
  rcases lt_trichotomy x 0 with h|h|h
  · rw [ite_eq_right h.ne]
    exact div_pos_of_neg_of_neg h (sinh_neg_iff.mpr (mul_neg_of_pos_of_neg pi_pos h))
  · simp [h,pi_pos]
  · rw [ite_eq_right h.ne']
    exact div_pos h (sinh_pos_iff.mpr (mul_pos pi_pos h))

def phase (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)

theorem phase_reflect (x : ℝ) : phase (-x) = conj (phase x) := by
  simp [phase,← Complex.exp_conj]

def mode (f : ℝ → ℝ → ℂ) (r : ℝ) :=
  ∫ θ in (-π)..π, phase (2*θ) * f r θ

theorem reflected {f g : ℝ → ℝ → ℂ} (h : ∀ r θ, g r (-θ) = conj (f r θ)) (r : ℝ) :
    mode g r = conj (mode f r) := by
  have e := intervalIntegral.integral_comp_neg (a:= -π) (b:=π) (fun θ => phase (2*θ) * g r θ)
  simp only [neg_neg,mul_neg,phase_reflect,h,← map_mul] at e
  unfold mode
  rw [← e,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    intervalIntegral.integral_of_le (by linarith [pi_pos]), integral_conj]

def wave (α : ℝ) (f : ℝ → ℝ → ℂ) (r : ℝ) := phase (α * log r) * mode f r

def pair (μ : Measure ℝ) (α : ℝ) (f g : ℝ → ℝ → ℂ) :=
  (∫ p : ℝ × ℝ, wave α f p.1 * wave (-α) g p.2 ∂μ.prod μ).re

theorem square (μ : Measure ℝ) [SFinite μ] (α : ℝ) {f g : ℝ → ℝ → ℂ}
    (h : ∀ r θ, g r (-θ) = conj (f r θ)) :
    pair μ α f g = Complex.normSq (∫ r, wave α f r ∂μ) := by
  have e : wave (-α) g = fun r => conj (wave α f r) := by
    funext r
    rw [wave,wave,neg_mul,phase_reflect,reflected h,map_mul]
  rw [pair,integral_prod_mul (wave α f) (wave (-α) g),e,integral_conj,Complex.mul_conj,
    Complex.ofReal_re]

variable {ι : Type*}
def term (μ : Measure ℝ) (K : ι → ℝ) (f : ι → ι → ℝ → ℝ → ℂ) (p : ι × ι) :=
  let α := K p.1 - K p.2
  let M := π^2 * (α^2 + 1) * exp (-π * (K p.1 + K p.2))
  (-(1/(2*π))) * thermal α * M * pair μ α (f p.1 p.2) (f p.2 p.1)

theorem sign (μ : Measure ℝ) [SFinite μ] (K : ι → ℝ) (f : ι → ι → ℝ → ℝ → ℂ)
    (h : ∀ i j r θ, f j i r (-θ) = conj (f i j r θ)) {q : ℝ} (hs : HasSum (term μ K f) q) :
    q ≤ 0 := by
  refine hasSum_le (g:=fun _ => (0:ℝ)) (fun p => ?_) hs hasSum_zero
  unfold term
  dsimp only
  rw [square μ _ (h _ _)]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (thermal_pos _).le)
      (by positivity)) (Complex.normSq_nonneg _)

/-- A is the transverse area. The two first-order replica contributions
are written separately to make their cancellation explicit. -/
theorem small_area (μ : Measure ℝ) [SFinite μ] (K : ι → ℝ) (f : ι → ι → ℝ → ℝ → ℂ)
    (h : ∀ i j r θ, f j i r (-θ) = conj (f i j r θ)) {q : ℝ} (hs : HasSum (term μ K f) q)
    (T S₂ common err : ℝ → ℝ) (ℏ E : ℝ)
    (localEnergy : Tendsto T (𝓝[>] 0) (𝓝 E))
    (higher : err =o[𝓝[>] 0] (fun A : ℝ => A))
    (replica : ∀ᶠ A in 𝓝[>] (0:ℝ),
      S₂ A = A * (2*π*T A/ℏ) + common A + (A*q - common A) + err A) :
    ∃ L ≤ 2*π*E/ℏ, Tendsto (fun A => S₂ A / A) (𝓝[>] 0) (𝓝 L) := by
  refine ⟨2*π*E/ℏ + q,add_le_of_nonpos_right (sign μ K f h hs),?_⟩
  have e := ((((localEnergy.const_mul (2*π)).div_const ℏ).add_const q).add
    higher.tendsto_div_nhds_zero)
  rw [add_zero] at e
  refine e.congr' ?_
  filter_upwards [replica,self_mem_nhdsWithin] with A ha hp
  have hp' := (mem_Ioi.mp hp).ne'
  rw [ha, show A * (2*π*T A/ℏ) + common A + (A*q - common A) + err A =
    (2*π*T A/ℏ+q)*A + err A by ring,add_div,mul_div_cancel_right₀ _ hp']
end
end Theory.NullEntropy
