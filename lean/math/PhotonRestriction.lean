import math.DirectionalDecay
import math.PhotonShell

/-!
# Restricting integrable spacetime tests to the photon cone

The Fourier transform along the light cone sees the time frequency as
the full energy. Three integrable line derivatives in time control the
spinor factor and leave a square-integrable envelope. No derivative
in a spatial coordinate is assumed.
-/
namespace Theory.MaxwellReadings
noncomputable section
set_option autoImplicit false
open MeasureTheory Set SpinFrame Matrix MaxwellModes
open scoped ComplexConjugate

abbrev Smearing := Bool → Fin 2 → Fin 2 → Four → ℂ

namespace Smearing
def time : Four := Pi.single 0 1

def adjoint (f : Smearing) : Smearing := fun b i j x => conj (f (!b) i j x)

theorem adjoint_adjoint (f : Smearing) : adjoint (adjoint f) = f := by
  funext b i j x
  simp [adjoint]

def value (u : Four → ℂ) (q : Four) : ℂ := ∫ x, u x * character q x

def response (f : Smearing) (b : Bool) (p : Point) : ℂ :=
  ∑ i, ∑ j, value (f b i j) (cone p) * strength (sheet b p) j i

theorem continuous_char (q : Four) : Continuous (character q) := by
  unfold character dotProduct Matrix.mulVec
  fun_prop

theorem norm_char (q x : Four) : ‖character q x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem add_char (q x y : Four) : character q (x+y) = character q x * character q y := by
  rw [character, Matrix.mulVec_add, dotProduct_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  rfl

theorem time_derivative (q x : Four) :
    HasLineDerivAt ℝ (character q) (-(q 0 : ℂ) * Complex.I * character q x) x time := by
  have e : q ⬝ᵥ (Gauge.metric *ᵥ time) = -q 0 := by
    simp [time, Gauge.metric, dotProduct, Fin.sum_univ_succ, Matrix.col]
  change HasDerivAt (fun t : ℝ => character q (x + t • time)) _ 0
  have r (t : ℝ) : character q (x + t • time) =
      character q x * Complex.exp ((-(q 0 : ℂ) * Complex.I) * t) := by
    rw [add_char]
    congr 1
    rw [character, mulVec_smul, dotProduct_smul, e, smul_eq_mul]
    push_cast
    ring_nf
  simp_rw [r]
  simpa [mul_comm] using
    (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.const_mul (-(q 0 : ℂ) * Complex.I)).cexp.const_mul
      (character q x))

theorem continuous_value {u : Four → ℂ} (hu : Integrable u) : Continuous (value u) := by
  refine continuous_of_dominated (bound := fun x => ‖u x‖)
    (fun q => hu.1.mul (continuous_char q).aestronglyMeasurable)
    (fun q => ae_of_all _ fun x => by rw [norm_mul, norm_char, mul_one]) hu.norm ?_
  refine ae_of_all _ fun x => continuous_const.mul ?_
  unfold character dotProduct
  fun_prop

/-- Only the first two coordinates of the cone chart grow without bound.
The third coordinate belongs to the unit interval. -/
theorem chart_bound {p : Point} (hp : p ∈ chart) : 1 + ‖p‖ ≤ 2 * (1 + ‖cone p 0‖) := by
  have a : 0 < p.1.1 := hp.1.1
  have b : 0 < p.1.2 := hp.1.2
  rw [cone_energy, Prod.norm_def, Prod.norm_def, Real.norm_of_nonneg a.le,
    Real.norm_of_nonneg b.le, Real.norm_of_nonneg hp.2.1.le, Real.norm_of_nonneg (by positivity),
    ← le_sub_iff_add_le']
  exact max_le (max_le (by linarith) (by linarith)) (by linarith [hp.2.2])

theorem decay {u : Four → ℂ} (hu : DirectionalDecay.Regular volume time 3 u) :
    ∃ C : ℝ, ∀ p ∈ chart, (1 + ‖p‖)^3 * ‖value u (cone p)‖ ≤ C := by
  obtain ⟨C,_,estimate⟩ := hu.decay
  refine ⟨2^3 * C, fun p hp => ?_⟩
  have e := estimate (character (cone p)) _ (continuous_char _) (norm_char _) (time_derivative _)
  rw [norm_mul, norm_neg, Complex.norm_I, mul_one, Complex.norm_real] at e
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (chart_bound hp) 3)
    (norm_nonneg _)).trans ?_
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left e (by positivity)

def envelope (p : Point) : ℝ := ((1 + ‖p‖)^2)⁻¹

theorem envelope_mem : MemLp envelope 2 MaxwellPackets.μ := by
  have m : Continuous envelope := by unfold envelope; fun_prop (disch := intro x; positivity)
  rw [chart_measure, memLp_two_iff_integrable_sq_norm m.aestronglyMeasurable]
  let _ := point_haar
  have h : Integrable (fun p : Point => (1 + ‖p‖) ^ (-(4 : ℝ))) volume :=
    integrable_one_add_norm (μ := volume (α := Point))
      (by norm_num [Point, MaxwellPackets.Point])
  refine h.restrict.congr (ae_of_all _ fun p => ?_)
  change (1 + ‖p‖) ^ (-(4 : ℝ)) = ‖envelope p‖ ^ 2
  rw [envelope, Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity)]
  norm_cast
  rw [inv_pow, ← pow_mul]

theorem continuous_component {u : Four → ℂ} (hu : Integrable u) (b : Bool) (i j : Fin 2) :
    Continuous (fun p => value u (cone p) * strength (sheet b p) i j) :=
  ((continuous_value hu).comp cone_continuous).mul
    ((sheet_continuous b i).mul (sheet_continuous b j))

theorem component_mem {u : Four → ℂ} (hu : DirectionalDecay.Regular volume time 3 u)
    (b : Bool) (i j : Fin 2) :
    MemLp (fun p => value u (cone p) * strength (sheet b p) i j) 2 MaxwellPackets.μ := by
  obtain ⟨C,e⟩ := decay hu
  refine envelope_mem.of_le_mul (c := 4 * C)
    (continuous_component hu.integrable b i j).aestronglyMeasurable ?_
  filter_upwards [chart_ae] with p hp
  rw [norm_mul, envelope, Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (strength_bound b i j hp) (norm_nonneg _))
    (by positivity : 0 ≤ (1 + ‖p‖)^2)).trans ?_
  linarith only [e p hp]

structure Local (f : Smearing) : Prop where
  integrable : ∀ b i j, Integrable (f b i j)
  compact : ∀ b i j, HasCompactSupport (f b i j)

/-- Both restrictions are needed for complex tests. -/
structure Admissible (f : Smearing) : Prop extends Local f where
  positive : ∀ b, MemLp (response f b) 2 MaxwellPackets.μ
  negative : ∀ b, MemLp (response (adjoint f) b) 2 MaxwellPackets.μ

variable {f : Smearing}

theorem Local.adjoint (h : Local f) : Local (Smearing.adjoint f) :=
  ⟨fun b i j => Complex.conjCLE.toContinuousLinearMap.integrable_comp (h.integrable (!b) i j),
    fun b i j => (h.compact (!b) i j).comp_left (g := conj) (map_zero _)⟩

theorem Admissible.adjoint (h : Admissible f) : Admissible (Smearing.adjoint f) :=
  ⟨h.toLocal.adjoint, h.negative, by rw [adjoint_adjoint]; exact h.positive⟩

theorem Local.continuous_response (h : Local f) (b : Bool) : Continuous (response f b) :=
  continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => continuous_component (h.integrable b i j) b j i

theorem response_mem (h : ∀ b i j, DirectionalDecay.Regular volume time 3 (f b i j))
    (b : Bool) : MemLp (response f b) 2 MaxwellPackets.μ :=
  memLp_finsetSum _ fun i _ =>
    memLp_finsetSum _ fun j _ => component_mem (h b i j) b j i

/-- Sufficient conditions expressed entirely in spacetime. -/
theorem of_time (h : ∀ b i j, DirectionalDecay.Regular volume time 3 (f b i j))
    (hc : ∀ b i j, HasCompactSupport (f b i j)) : Admissible f :=
  ⟨⟨fun b i j => (h b i j).integrable, hc⟩, response_mem h,
    response_mem (fun b i j => (h (!b) i j).conjugate)⟩

theorem of_contDiff (h : ∀ b i j, ContDiff ℝ 3 (f b i j))
    (hc : ∀ b i j, HasCompactSupport (f b i j)) : Admissible f :=
  of_time (fun b i j => DirectionalDecay.of_contDiff time (h b i j) (hc b i j)) hc

end Smearing
end
end Theory.MaxwellReadings
