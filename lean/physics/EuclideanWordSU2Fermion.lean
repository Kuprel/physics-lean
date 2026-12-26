import math.EuclideanWordSU2Fermion

/-!
# Wilson's SU(2) theory on a circle is a free fermion

An element of SU(2) has eigenvalues `e^{iθ}` and `e^{-iθ}`. A class function, such as a
wavefunction of the holonomy on a spatial circle, depends only on the angle `θ`, and it is
unchanged when the two eigenvalues are exchanged, `θ ↦ -θ`. Weyl's formula multiplies it by
`√2 sin θ`. The product is an odd function of `θ`, and the invariant measure of SU(2) becomes the
flat measure on the circle. The character of spin `j/2` becomes `√2 sin((j+1)θ)`. The energy
`τ j(j+2)/2` of row 7f is the free kinetic energy `τ (j+1)²/2` of that wave, minus the constant
`τ/2`. So the continuum SU(2) theory is a free particle on the circle whose wavefunction is odd
under the exchange of the two eigenvalues: Douglas's free fermion in the SU(2) case.

This file builds that theory from the winding theory of row 7i. The wavefunctions are the
square-integrable functions of the angle. The transfer step is `e^{τ/2}` times the winding step,
sandwiched between projections onto odd functions. The vacuum is `√2 sin θ` and the probes are
the Wilson loops `(1 + cos x cos θ)/2`. The waves `√2 sin((j+1)θ)` give an isometry from the spins
of row 7f that intertwines every letter, so the tables agree with `su2Limit τ`. With row 7j,
Wilson's SU(2) lattice tables converge to the tables of the fermion. The method of images gives
its propagator: the winding kernel minus its mirror image.

For U(N) the analogous statement is a system of `N` free fermions on the circle. That case, and
its large-`N` limit, are not treated here.
-/
namespace Theory.EuclideanWord.Fermion
noncomputable section
set_option autoImplicit false

open MeasureTheory Filter Topology Kernel Flux CyclicDictionary Winding
open scoped InnerProductSpace ComplexConjugate Real

local notation "𝕋" => AddCircle (2 * π)
local notation "μ𝕋" => AddCircle.haarAddCircle (T := 2 * π)
local notation "ℓ[" T "]" => ContinuousMap.toLp (E := ℂ) 2 (WilsonTransfer.Step.μ T) ℂ

section Odd
variable {τ : ℝ} (hτ : 0 < τ)

/-! ## The waves `√2 sin(aθ)` -/

/-- The coefficient `-i/√2`. -/
def cF : ℂ := -Complex.I / Real.sqrt 2

theorem cF_sq : conj cF * cF = 1/2 := by
  rw [cF, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, div_mul_div_comm, neg_neg,
    mul_neg, Complex.I_mul_I, neg_neg, ← pow_two, sqrt_two_sq]

/-- The wave `√2 sin(aθ)`, written with Fourier modes as `-(i/√2)(e^{iaθ} - e^{-iaθ})`. -/
def sineFun (a : ℤ) : C(𝕋, ℂ) := cF • (AddCircle.fourier a - AddCircle.fourier (-a))

theorem sineFun_coe (a : ℤ) (t : ℝ) :
    sineFun a (t : 𝕋) = ((Real.sqrt 2 * Real.sin (a * t) : ℝ) : ℂ) := by
  have hπ : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have e1 : AddCircle.fourier a (t : 𝕋) = Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    rw [div_eq_iff hπ]
    ring
  have e2 : AddCircle.fourier (-a) (t : 𝕋) = Complex.exp ((-((a * t : ℝ) : ℂ)) * Complex.I) := by
    rw [AddCircle.fourier_coe_apply]
    congr 1
    push_cast
    rw [div_eq_iff hπ]
    ring
  rw [sineFun, smul_apply, sub_apply, e1, e2, smul_eq_mul, cF,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, div_mul_eq_mul_div,
    div_eq_iff sqrt_two_ne]
  push_cast
  linear_combination (-2 * Complex.sin ((a : ℂ) * t)) * Complex.I_sq -
    Complex.sin ((a : ℂ) * t) * sqrt_two_sq

/-- **Weyl's formula.** The wave of spin `j/2` is `√2 sin θ` times the character
`U_j(cos θ)` of row 7j. -/
theorem sineFun_weyl (j : ℕ) (t : ℝ) :
    sineFun ((j : ℤ) + 1) (t : 𝕋) =
      ((Real.sqrt 2 * Real.sin t * SU2Haar.cheb j (Real.cos t) : ℝ) : ℂ) := by
  rw [sineFun_coe]
  congr 1
  push_cast
  rw [← SU2Haar.cheb_cos j t]
  ring

/-- The wave `√2 sin(aθ)` as a wavefunction. -/
def sine (a : ℤ) : Lp ℂ 2 (windStep τ hτ).μ := ℓ[windStep τ hτ] (sineFun a)

theorem sine_split (a : ℤ) :
    sine hτ a = cF • (ℓ[windStep τ hτ] (AddCircle.fourier a) - ℓ[windStep τ hτ] (AddCircle.fourier (-a))) := by
  rw [sine, sineFun, map_smul, map_sub]

theorem sine_zero : sine hτ 0 = 0 := by
  rw [sine_split, neg_zero, sub_self, smul_zero]

theorem mirror_sine (a : ℤ) : mirror hτ (sine hτ a) = -sine hτ a := by
  rw [sine_split, map_smul, map_sub, mirror_fourier, mirror_fourier, neg_neg, ← smul_neg,
    neg_sub]

theorem oddPart_sine (a : ℤ) : oddPart hτ (sine hτ a) = sine hτ a := by
  rw [oddPart_apply, mirror_sine, sub_neg_eq_add, ← two_smul ℂ (sine hτ a), smul_smul,
    show (1/2 : ℂ) * 2 = 1 by norm_num, one_smul]

theorem T_sine (a : ℤ) :
    (windSample τ hτ).T (sine hτ a) = ((fluxWeight τ a : ℝ) : ℂ) • sine hτ a := by
  rw [sine_split, map_smul, map_sub, T_fourier hτ, T_fourier hτ, fluxWeight_neg]
  module

theorem fermionStep_sine (a : ℤ) :
    fermionStep hτ (sine hτ a) = ((Real.exp (τ / 2) * fluxWeight τ a : ℝ) : ℂ) • sine hτ a := by
  rw [fermionStep, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, oddPart_sine, T_sine, map_smul, oddPart_sine, smul_smul,
    Complex.ofReal_mul]

theorem inner_sine {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    ⟪sine hτ a, sine hτ b⟫_ℂ = if a = b then 1 else 0 := by
  rw [sine_split, sine_split, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_fourier, inner_fourier, inner_fourier, inner_fourier, ← mul_assoc,
    cF_sq]
  split_ifs <;> first | omega | norm_num

/-- The fermion state of spin `j/2`: the wave `√2 sin((j+1)θ)`. -/
def sF (j : ℕ) : Lp ℂ 2 (windStep τ hτ).μ := sine hτ ((j : ℤ) + 1)

theorem sF_orthonormal : Orthonormal ℂ (sF hτ) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [sF, sF, inner_sine hτ (a := (i : ℤ) + 1) (b := (j : ℤ) + 1) (by omega) (by omega)]
  by_cases h : i = j
  · rw [ite_eq_left (show (i : ℤ) + 1 = (j : ℤ) + 1 by rw [h]), ite_eq_left h]
  · rw [ite_eq_right (show ¬((i : ℤ) + 1 = (j : ℤ) + 1) by omega), ite_eq_right h]

theorem fermionStep_sF (j : ℕ) :
    fermionStep hτ (sF hτ j) =
      ((Real.exp (-(τ * ((j : ℝ) * (j + 2) / 2))) : ℝ) : ℂ) • sF hτ j := by
  have e : Real.exp (τ / 2) * fluxWeight τ ((j : ℤ) + 1) =
      Real.exp (-(τ * ((j : ℝ) * (j + 2) / 2))) := by
    rw [fluxWeight, ← Real.exp_add]
    congr 1
    push_cast
    ring
  rw [sF, fermionStep_sine, e]

/-- The isometry from the spins of row 7f to the odd wavefunctions: spin `j/2` goes to
`√2 sin((j+1)θ)`. -/
def VF : L2 ℕ →ₗᵢ[ℂ] Lp ℂ 2 (windStep τ hτ).μ :=
  (sF_orthonormal hτ).orthogonalFamily.linearIsometry

theorem VF_single (j : ℕ) (z : ℂ) : VF hτ (lp.single 2 j z) = z • sF hτ j := by
  rw [VF, OrthogonalFamily.linearIsometry_apply_single, LinearIsometry.toSpanSingleton_apply]

theorem VF_ketN (j : ℕ) : VF hτ (ketN j) = sF hτ j :=
  (VF_single hτ j 1).trans (one_smul ℂ _)

end Odd

section Probe
variable {τ : ℝ} (hτ : 0 < τ)

theorem A_sine (x : ℝ) (a : ℤ) :
    mult (windStep τ hτ) (fprobe x) (sine hτ a) =
      (1/2 : ℂ) • sine hτ a + ((Real.cos x : ℂ) / 4) • (sine hτ (a + 1) + sine hτ (a - 1)) := by
  have e1 : -a + 1 = -(a - 1) := by ring
  have e2 : -a - 1 = -(a + 1) := by ring
  rw [sine_split, sine_split, sine_split, map_smul, map_sub, mult_vec, mult_vec, fprobe_fourier,
    fprobe_fourier, e1, e2]
  simp only [map_add, map_smul]
  module

theorem A_sF_zero (x : ℝ) :
    mult (windStep τ hτ) (fprobe x) (sF hτ 0) =
      (1/2 : ℂ) • sF hτ 0 + (strength x / 4) • sF hτ 1 := by
  have h0 : sF hτ 0 = sine hτ 1 := by simp [sF]
  have h1 : sF hτ 1 = sine hτ 2 := by norm_num [sF]
  have e1 : (1 : ℤ) + 1 = 2 := by norm_num
  have e2 : (1 : ℤ) - 1 = 0 := by norm_num
  rw [h0, h1, A_sine, e1, e2, sine_zero, add_zero]
  rfl

theorem A_sF_succ (x : ℝ) (k : ℕ) :
    mult (windStep τ hτ) (fprobe x) (sF hτ (k + 1)) =
      (1/2 : ℂ) • sF hτ (k + 1) + (strength x / 4) • sF hτ (k + 2) +
        (conj (strength x) / 4) • sF hτ k := by
  have e1 : sF hτ (k + 2) = sine hτ (((k + 1 : ℕ) : ℤ) + 1 + 1) := by
    rw [sF]
    congr 1
  have e2 : sF hτ k = sine hτ (((k + 1 : ℕ) : ℤ) + 1 - 1) := by
    rw [sF]
    congr 1
    push_cast
    ring
  have hs : conj (strength x) = strength x := Complex.conj_ofReal _
  rw [e1, e2, hs, sF, A_sine]
  unfold strength
  module

end Probe

/-! ## The fermion -/

/-- **The fermion on the circle.** Odd wavefunctions of the holonomy angle, the winding step of
row 7i restricted to them, the vacuum `√2 sin θ` and the SU(2) Wilson-loop probes. -/
def fermion (τ : ℝ) (hτ : 0 < τ) : Sample ℝ (Lp ℂ 2 (windStep τ hτ).μ) where
  T := fermionStep hτ
  pos := fermionStep_pos hτ
  bound := fermionStep_norm hτ
  Ω := sF hτ 0
  normalized := (sF_orthonormal hτ).1 0
  fixed := by
    rw [fermionStep_sF]
    simp
  A x := mult (windStep τ hτ) (fprobe x)
  positive x := mult_pos (windStep τ hτ) (fprobe x) fun θ => (fprobe_unit x θ).1
  contraction x :=
    (norm_mult (windStep τ hτ) (fprobe x)).trans (unit_norm (fprobe x) (fprobe_unit x))

section Dictionary
variable {τ : ℝ} (hτ : 0 < τ)

/-- The vacua correspond: spin `0` is the wave `√2 sin θ`. -/
theorem V_vac : VF hτ (su2Limit τ hτ.le).Ω = (fermion τ hτ).Ω := VF_ketN hτ 0

/-- The transfer operators correspond. -/
theorem V_T (v : L2 ℕ) :
    VF hτ ((su2Limit τ hτ.le).T v) = (fermion τ hτ).T (VF hτ v) := by
  have h := SU2Links.ext_singleN ((VF hτ).toContinuousLinearMap.comp (su2Limit τ hτ.le).T)
    ((fermion τ hτ).T.comp (VF hτ).toContinuousLinearMap) (fun j => by
      have hT : (su2Limit τ hτ.le).T (lp.single 2 j 1) =
          ((Real.exp (-(τ * ((j : ℝ) * (j + 2) / 2))) : ℝ) : ℂ) • lp.single 2 j 1 :=
        diag_single (fun j : ℕ => Real.exp (-(τ * ((j : ℝ) * (j + 2) / 2))))
          (fun _ => abs_le_one (Real.exp_pos _).le (limit_le hτ.le _ (by positivity))) j 1
      show VF hτ ((su2Limit τ hτ.le).T (lp.single 2 j 1)) =
        fermionStep hτ (VF hτ (lp.single 2 j 1))
      rw [hT, map_smul, VF_single, one_smul, fermionStep_sF])
  exact DFunLike.congr_fun h v

/-- Each flux probe corresponds to its Wilson-loop partner. -/
theorem V_A (x : ℝ) (v : L2 ℕ) :
    VF hτ ((su2Limit τ hτ.le).A x v) = (fermion τ hτ).A x (VF hτ v) := by
  have h := SU2Links.ext_singleN ((VF hτ).toContinuousLinearMap.comp ((su2Limit τ hτ.le).A x))
    (((fermion τ hτ).A x).comp (VF hτ).toContinuousLinearMap) (fun j => by
      show VF hτ ((su2Limit τ hτ.le).A x (lp.single 2 j 1)) =
        mult (windStep τ hτ) (fprobe x) (VF hτ (lp.single 2 j 1))
      rcases j with _ | k
      · have hA : (su2Limit τ hτ.le).A x (lp.single 2 0 1) =
            (1/2 : ℂ) • ketN 0 + (strength x / 4) • ketN 1 :=
          probe_ketN (strength x)
        rw [hA, VF_single, one_smul, A_sF_zero, map_add, map_smul, map_smul, VF_ketN, VF_ketN]
      · have hA : (su2Limit τ hτ.le).A x (lp.single 2 (k + 1) 1) = (1/2 : ℂ) • ketN (k + 1) +
            (strength x / 4) • ketN (k + 2) + (conj (strength x) / 4) • ketN k :=
          SU2Links.probe_ketN_succ (strength x) k
        rw [hA, VF_single, one_smul, A_sF_succ, map_add, map_add, map_smul, map_smul, map_smul,
          VF_ketN, VF_ketN, VF_ketN])
  exact DFunLike.congr_fun h v

theorem V_letters (a : Symbol ℝ) (v : L2 ℕ) :
    VF hτ ((su2Limit τ hτ.le).letters a v) = (fermion τ hτ).letters a (VF hτ v) := by
  cases a with
  | none => exact V_T hτ v
  | some x =>
    show VF hτ ((su2Limit τ hτ.le).T ((su2Limit τ hτ.le).A x ((su2Limit τ hτ.le).T v))) =
      (fermion τ hτ).T ((fermion τ hτ).A x ((fermion τ hτ).T (VF hτ v)))
    rw [V_T, V_A, V_T]

/-- **The continuum SU(2) theory on a circle is a free fermion.** The fermion has the tables of
the continuum flux theory `su2Limit τ` of row 7f. -/
theorem fermion_tables (w : List (Symbol ℝ)) :
    (fermion τ hτ).table w = (su2Limit τ hτ.le).table w :=
  (Links.iso_responses (VF hτ) (V_vac hτ) (V_letters hτ) w).symm

/-- The area law in the fermion picture. -/
theorem fermion_pair (x y : ℝ) :
    (fermion τ hτ).table [some y, some x] =
      ((1/4 + Real.exp (-(3 * τ)) * Real.cos x * Real.cos y / 16 : ℝ) : ℂ) := by
  rw [fermion_tables, su2Limit_pair]

/-- **Wilson's SU(2) lattice theory converges to the fermion.** If `β → ∞` while the numbers of
links `L` and of transfer steps per letter `n` satisfy `L n/β → τ`, the tables of Wilson's theory
on a circle of links converge to those of the free fermion. -/
theorem lattice_fermion {ι : Type*} {l : Filter ι} {β : ι → ℝ} {L n : ι → ℕ}
    (hβ0 : ∀ k, 0 < β k) (hL : ∀ k, 0 < L k) (hn1 : ∀ k, 1 ≤ n k)
    (hβ : Tendsto β l atTop) (hLn : Tendsto (fun k => (L k : ℝ) * n k / β k) l (𝓝 τ))
    (w : List (Symbol ℝ)) :
    Tendsto (fun k => (SU2Links.lattice (L k) (SU2Links.links (L k)) (hβ0 k)).table
      (Abelian.spread (n k) w)) l (𝓝 ((fermion τ hτ).table w)) := by
  rw [fermion_tables]
  exact SU2Links.lattice_tendsto hβ0 hL hn1 hτ.le hβ hLn w

end Dictionary
end
end Theory.EuclideanWord.Fermion
