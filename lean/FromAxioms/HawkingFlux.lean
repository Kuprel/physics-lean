import FromAxioms.CollapseQuanta
import FromAxioms.RadialFlux

/-!
# Schwarzschild late-time occupation

Use a regular ingoing cut in the Schwarzschild exterior, with the
escaping affine half-line U = −(r−R)/R. Translate an outgoing packet
in Killing time and trace it back to this cut. The classical input is
a regular, decaying transmitted radiation field (CollapseRays.Trace)
with the stationary transmission amplitude of the partial wave. The
reflected part is positive frequency at past infinity. The incoming
channel is in vacuum. On the cut take the affine vacuum two-point
function plus a continuous remainder with bounded U V C(U,V).

The count per frequency is defined by the positive-affine-mode
projections and the two-point correction. Both terms have limits.
This separates the quantum calculation from the classical scattering
estimates. Units c = ℏ = k_B = 1.
-/
namespace FromAxioms.HawkingFlux
open CollapseRays CollapseQuanta RindlerProduct RindlerMixing
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate
noncomputable section

def affine (R T x : ℝ) := -(shrink R T * exp (2*π*x))

theorem jacobian (R T x : ℝ) :
    HasDerivAt (affine R T) (2*π*affine R T x) x := by
  convert (((hasDerivAt_id' x).const_mul (2*π)).exp.const_mul (shrink R T)).neg using 1 <;> try rfl
  simp [affine]
  ring

structure Regular where
  C : ℝ × ℝ → ℂ
  cont : Continuous C
  bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ u v : ℝ, ‖((2*π*u)*(2*π*v):ℝ) • C (u,v)‖ ≤ B

namespace Regular
variable (K : Regular) {R : ℝ}

def weighted (p : ℝ × ℝ) := ((2*π*p.1)*(2*π*p.2):ℝ) • K.C p

def integrand (F : Trace R) (T : ℝ) (p : ℝ × ℝ) :=
  conj (F.shell T p.1) * F.shell T p.2 *
    K.weighted (affine R T p.1,affine R T p.2)

def correction (F : Trace R) (T : ℝ) :=
  (∫ p, K.integrand F T p ∂(volume.prod volume)).re

set_option maxHeartbeats 1500000 in
theorem small (F : Trace R) (hR : 0 < R) :
    Tendsto (K.correction F) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := F.bound hR
  obtain ⟨B,hB,hb⟩ := K.bound
  let b (x : ℝ) := C * (1+x^2)⁻¹
  have hi : Integrable b := integrable_inv_one_add_sq.const_mul C
  have hw : Continuous K.weighted := by
    have := K.cont
    unfold weighted
    fun_prop
  have h : Tendsto (fun T => ∫ p, K.integrand F T p ∂(volume.prod volume)) atTop
      (𝓝 (∫ _p : ℝ × ℝ, (0:ℂ) ∂(volume.prod volume))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (μ := (volume : Measure ℝ).prod (volume : Measure ℝ))
      (fun p : ℝ × ℝ => b p.1*b p.2*B) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun T => Continuous.aestronglyMeasurable ?_
      unfold integrand affine
      fun_prop
    · filter_upwards [eventually_ge_atTop 0] with T ht
      filter_upwards with p
      simp only [integrand,norm_mul,Complex.norm_conj]
      exact mul_le_mul (mul_le_mul (hC T ht _) (hC T ht _) (norm_nonneg _)
        ((norm_nonneg _).trans (hC T ht _))) (hb _ _) (norm_nonneg _)
        (mul_nonneg ((norm_nonneg _).trans (hC T ht _)) ((norm_nonneg _).trans (hC T ht _)))
    · exact (hi.mul_prod hi).mul_const B
    · filter_upwards with p
      have ha (x : ℝ) : Tendsto (fun T => affine R T x) atTop (𝓝 0) := by
        simpa [affine] using! ((shrinking hR).mul_const (exp (2*π*x))).neg
      have hz := (hw.tendsto (0,0)).comp ((ha p.1).prodMk_nhds (ha p.2))
      have h0 : K.weighted (0,0) = 0 := by simp [weighted]
      rw [h0] at hz
      simpa only [integrand,Function.comp_def,mul_zero,Complex.star_def] using!
        (((F.pointwise hR p.1).star.mul (F.pointwise hR p.2)).mul hz)
  simpa [correction,Function.comp_def] using! (Complex.continuous_re.tendsto _).comp h

end Regular


theorem creation {s : ℝ} (hs : 0 < s) :
    β s ^ 2 = 1/(exp (2*π*s)-1) := by
  have he : 1 < exp (2*π*s) := one_lt_exp_iff.mpr (by positivity)
  have heq : β s ^ 2 * exp (2*π*s) = α s ^ 2 := by
    rw [β,mul_pow,RindlerWaves.ratio,← exp_nat_mul,mul_assoc,← exp_add]
    push_cast
    rw [show (2:ℝ)*-(π*s) + 2*π*s = 0 by ring,exp_zero,mul_one]
  rw [eq_div_iff (sub_pos.mpr he).ne',mul_sub,heq,mul_one,RindlerMixing.norm hs]

variable {G M ω : ℝ}

/-- Angular boost frequency corresponding to Killing frequency ω. -/
def freq (G M ω : ℝ) := 4*G*M*ω

theorem phase (G M ω t : ℝ) (hg : 0 < G) (hm : 0 < M) :
    plane (freq G M ω) (t / (2*(2*G*M))) 0 =
      Complex.exp (-Complex.I * ω * t) := by
  unfold plane freq
  push_cast
  congr 1
  have gn : (G:ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  have mn : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  ring

/-- Unnormalized spectral density of the outgoing packet. -/
def count (K : Regular) {R : ℝ} (F : Trace R) (s : ℝ) (a b c : ℝ → ℂ) (T : ℝ) :=
  occupation s (F.shell T) (a T) (b T) (c T) + K.correction F T

theorem packet_limit (K : Regular) (F : Trace (2*G*M)) (hg : 0 < G) (hm : 0 < M)
    (hw : 0 < ω) (a b c : ℝ → ℂ)
    (hp : coefficient F.limit (freq G M ω) = 0) :
    Tendsto (count K F (freq G M ω) a b c) atTop
      (𝓝 (‖coefficient F.limit (-(freq G M ω))‖^2 / (exp (8*π*G*M*ω) - 1))) := by
  have hr : 0 < 2*G*M := by positivity
  have hs : 0 < freq G M ω := by unfold freq; positivity
  have h₁ := ((F.spectrum hr (freq G M ω)).norm.pow 2).const_mul (α (freq G M ω)^2)
  have h₂ := ((F.spectrum hr (-freq G M ω)).norm.pow 2).const_mul (β (freq G M ω)^2)
  have h := (h₁.add h₂).add (K.small F hr)
  have e : 2*π*freq G M ω = 8*π*G*M*ω := by unfold freq; ring
  simp only [hp,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    mul_zero,zero_add,add_zero] at h
  unfold count
  simp only [pair hs]
  convert h using 2
  rw [creation hs,e]
  ring



/-- One partial wave. The static exterior does not mix Killing
frequencies. On the transmitted side of a scattering solution the
conjugated packet picks up the conjugate transmission amplitude. -/
structure Channel (G M ω : ℝ) (l : ℕ) where
  packet : Test
  trace : Trace (2*G*M)
  r : ℝ → ℝ
  f : ℝ → ℂ
  p : ℝ → ℂ
  T : ℂ
  R : ℂ
  first : ∀ x, HasDerivAt f (p x) x
  second : ∀ x, HasDerivAt p (((RadialFlux.potential G M l (r x) - ω^2 : ℝ) : ℂ) * f x) x
  incident : Tendsto (RadialFlux.incoming ω f p) atTop (𝓝 1)
  reflected : Tendsto (RadialFlux.outgoing ω f p) atTop (𝓝 R)
  transmitted : Tendsto (RadialFlux.incoming ω f p) atBot (𝓝 T)
  no_source : Tendsto (RadialFlux.outgoing ω f p) atBot (𝓝 0)
  nonzero : coefficient packet (-freq G M ω) ≠ 0
  oriented : coefficient packet (freq G M ω) = 0
  scatter : ∀ s, |s| = freq G M ω →
    coefficient trace.limit s = conj T * coefficient packet s

namespace Channel
variable {l : ℕ} (C : Channel G M ω l)

def Γ := ‖C.T‖^2

theorem fraction (hw : 0 < ω) : C.Γ = 1-‖C.R‖^2 ∧ C.Γ ∈ Set.Icc (0:ℝ) 1 :=
  RadialFlux.balance (V := fun x => RadialFlux.potential G M l (C.r x))
    hw C.first C.second C.incident C.reflected C.transmitted C.no_source

def occupationAt (K : Regular) (a b c : ℝ → ℂ) (t : ℝ) :=
  count K C.trace (freq G M ω) a b c t / ‖coefficient C.packet (-freq G M ω)‖^2

/-- The late-time occupation per unit packet intensity. The three
annihilation amplitudes, including the reflected part, drop out.
An incoming detector has no creation term in the in-vacuum. -/
theorem hawking (K : Regular) (hg : 0 < G) (hm : 0 < M)
    (hw : 0 < ω) (a b c : ℝ → ℂ) :
    Tendsto (C.occupationAt K a b c) atTop
      (𝓝 (C.Γ / (exp (8*π*G*M*ω) - 1))) ∧
    C.Γ = 1 - ‖C.R‖^2 ∧ (∀ i j k, number i j k 0 0 = 0) := by
  refine ⟨?_,(C.fraction hw).1,incoming⟩
  have hs : 0 < freq G M ω := by unfold freq; positivity
  have zero : coefficient C.trace.limit (freq G M ω) = 0 := by
    rw [C.scatter _ (abs_of_pos hs),C.oriented,mul_zero]
  have e := packet_limit K C.trace hg hm hw a b c zero
  have he := C.scatter (-freq G M ω) (by rw [abs_neg, abs_of_pos hs])
  rw [he,norm_mul,Complex.norm_conj,mul_pow] at e
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr C.nonzero)
  have h := e.div_const (‖coefficient C.packet (-freq G M ω)‖^2)
  rw [div_right_comm,mul_div_cancel_right₀ _ hn] at h
  exact h

end Channel


end
end FromAxioms.HawkingFlux
