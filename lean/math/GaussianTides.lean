import math.JacobiBlocks
import math.JacobiCovariance

/-!
# Recovering a tidal history from one Gaussian probe

Use the Schrödinger Weyl system, unit momentum scale and the same normalized
isotropic Gaussian at every launch. A reading is the squared modulus of one
Fourier coefficient of the evolved position density. Neither a phase of the
propagator nor a momentum measurement enters the data.
-/

namespace Theory.JacobiEvolution
noncomputable section
open Matrix Weyl Weyl.Model MeasureTheory FourierTransform WithLp
open scoped Matrix.Norms.Operator InnerProductSpace Real

abbrev Probe (m : ℕ) := Fin m → ℝ
abbrev Packet (m : ℕ) := Space (Axis m)

private theorem inhabited_packet (m : ℕ) : Nontrivial (Packet m) := by
  have pos := Metric.measure_ball_pos volume (0 : Axis m) (show (0:ℝ) < 1 from one_pos)
  have fin : volume (Metric.ball (0 : Axis m) 1) < ⊤ := measure_ball_lt_top
  apply nontrivial_of_ne (indicatorConstLp 2 measurableSet_ball fin.ne (1 : ℂ)) 0
  intro e
  have t := congrArg (fun u : Packet m => ‖u‖) e
  have p := ENNReal.toReal_pos pos.ne' fin.ne
  simp only [norm_indicatorConstLp (by norm_num : (2 : ENNReal) ≠ 0) ENNReal.ofNat_ne_top,
    norm_one, one_mul, norm_zero, measureReal_def] at t
  exact (Real.rpow_pos_of_pos p _).ne' t

attribute [local instance] inhabited_packet

def packet (m : ℕ) : Packet m :=
  ((system (Axis m)).gaussian_vector regular).choose

theorem packet_unit (m : ℕ) : ‖packet m‖ = 1 :=
  ((system (Axis m)).gaussian_vector regular).choose_spec.1

variable {m : ℕ}

theorem packet_gaussian (z : Phase m) :
    ⟪packet m, (system (Axis m)).W z (packet m)⟫_ℂ = gaussian z :=
  ((system (Axis m)).gaussian_vector regular).choose_spec.2 z

/-- The density |ψ|² as a complex-valued function for the Fourier transform. -/
def density (ψ : Packet m) (x : Axis m) : ℂ := ⟪ψ x, ψ x⟫_ℂ

theorem density_eq (ψ : Packet m) (x : Axis m) : density ψ x = (‖ψ x‖ : ℂ) ^ 2 :=
  inner_self_eq_norm_sq_to_K _

def power (ψ : Packet m) (v : Probe m) : ℝ :=
  ‖𝓕 (density ψ) (toLp 2 v)‖ ^ 2

/-- A set of frequencies separates symmetric matrices by their quadratic forms. -/
def Separates (D : Set (Probe m)) : Prop :=
  ∀ H : Screen m, H.IsSymm → (∀ v ∈ D, v ⬝ᵥ H *ᵥ v = 0) → H = 0

namespace Tidal
variable (F : Tidal m) [NeZero m] (s t : ℝ)

def propagator : Operators (Packet m) :=
  ((canonical_motion 1 F.cont F.symm).quantize (system (Axis m)) regular irreducible).choose

theorem implements :
    Quantizes (system (Axis m)) (motion 1 F.cont) F.propagator :=
  ((canonical_motion 1 F.cont F.symm).quantize (system (Axis m)) regular irreducible).choose_spec

def reading (v : Probe m) := power (F.propagator s t (packet m)) v

private theorem reverse_block :
    V F.K t (0,1) s = (J F.K s (1,0) t)ᵀ := by
  have h := wronskian F.symm (deviation F.cont s (1,0))
    (deviation F.cont t (0,1)) t s
  simpa [J,V,initial F.cont] using h

omit [NeZero m] in
private theorem square (A : Screen m) (v : Probe m) :
    ‖(Aᵀ).toEuclideanLin (toLp 2 v)‖ ^ 2 = v ⬝ᵥ (A * Aᵀ) *ᵥ v := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, ofLp_toLp, ofLp_toLp, star_trivial,
    ← mulVec_mulVec, dotProduct_mulVec v A, mulVec_transpose]

theorem backward_norm (v : Probe m) :
    ‖motion 1 F.cont t s (point 0 (toLp 2 v))‖ ^ 2 = v ⬝ᵥ F.width s t *ᵥ v := by
  have h := angular_motion F.cont (r := 1) one_ne_zero t s (toLp 2 v)
  rw [one_smul, one_smul] at h
  have b := reciprocal F.cont F.symm s t
  rw [h, prod_norm_sq_eq_of_L2]
  simp only [point, toLp_fst, toLp_snd, F.reverse_block s t, ← neg_eq_iff_eq_neg.mpr b,
    map_neg, LinearMap.neg_apply, norm_neg, square, width, add_mulVec, dotProduct_add]
  exact add_comm _ _

/-- This holds for *every* continuous unitary implementation of the motion. -/
theorem power_formula {U : Operators (Packet m)}
    (hu : Quantizes (system (Axis m)) (motion 1 F.cont) U) (v : Probe m) :
    power (U s t (packet m)) v = Real.exp (-π * (v ⬝ᵥ F.width s t *ᵥ v)) := by
  let ψ := U s t (packet m)
  let z : Phase m := point 0 (toLp 2 v)
  have e : 𝓕 (density ψ) (toLp 2 v) = ⟪(system (Axis m)).W z ψ, ψ⟫_ℂ :=
    (modulated_inner ψ ψ (toLp 2 v)).symm
  unfold power
  rw [e, norm_inner_symm]
  have c := hu.character (canonical_motion 1 F.cont F.symm) s t z (packet m)
  rw [packet_gaussian] at c
  change ‖⟪U s t (packet m), (system (Axis m)).W z (U s t (packet m))⟫_ℂ‖ ^ 2 = _
  rw [c, gaussian, Complex.norm_exp, sq, ← Real.exp_add]
  simp only [z, F.backward_norm s t v, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_div, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  ring

theorem reading_formula (v : Probe m) :
    F.reading s t v = Real.exp (-π * (v ⬝ᵥ F.width s t *ᵥ v)) :=
  F.power_formula s t F.implements v

theorem log_reading (v : Probe m) :
    -Real.log (F.reading s t v) / π = v ⬝ᵥ F.width s t *ᵥ v := by
  rw [reading_formula, Real.log_exp]
  field_simp

theorem width_eq (G : Tidal m) {D : Set (Probe m)} (d : Separates D)
    (e : ∀ v ∈ D, F.reading s t v = G.reading s t v) :
    F.width s t = G.width s t := by
  apply sub_eq_zero.mp
  apply d _ ((F.width_symm s t).sub (G.width_symm s t))
  intro v hv
  rw [sub_mulVec, dotProduct_sub, ← F.log_reading s t, ← G.log_reading s t, e v hv, sub_self]

theorem local_recovery (G : Tidal m) {D : Set (Probe m)} (d : Separates D)
    (e : ∀ᶠ u in nhds t, ∀ v ∈ D, F.reading s u v = G.reading s u v) :
    F.K t = G.K t := by
  have h : Filter.EventuallyEq (nhds t) (F.width s) (G.width s) :=
    e.mono fun u hu => F.width_eq s u G d hu
  exact F.force_of_jet s t G h.eq_of_nhds h.deriv.eq_of_nhds h.deriv.deriv.eq_of_nhds

theorem recovery (G : Tidal m) {D : Set (Probe m)} (d : Separates D)
    (e : ∀ t, ∀ v ∈ D, F.reading s t v = G.reading s t v) : F.K = G.K := by
  funext u
  exact F.local_recovery s u G d (Filter.Eventually.of_forall e)

end Tidal
end
end Theory.JacobiEvolution
