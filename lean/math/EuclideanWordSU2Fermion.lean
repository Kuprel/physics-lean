import math.EuclideanWordWinding
import math.EuclideanWordSU2Links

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

/-! ## The mirror of the circle -/

/-- The negation of angles, as a continuous map. -/
def negMap : C(𝕋, 𝕋) := ⟨Neg.neg, continuous_neg⟩

instance haar_regular : (μ𝕋).Regular :=
  show (Measure.addHaarMeasure ⊤ : Measure 𝕋).Regular from inferInstance

theorem neg_preserving : MeasurePreserving (Neg.neg : 𝕋 → 𝕋) μ𝕋 μ𝕋 :=
  Measure.measurePreserving_neg _

theorem fourier_comp_neg (m : ℤ) : (fourier m).comp negMap = fourier (-m) := by
  ext θ
  show fourier m (-θ) = fourier (-m) θ
  rw [fourier_apply, fourier_apply, smul_neg, neg_smul]

section Odd
variable {τ : ℝ} (hτ : 0 < τ)

/-- The mirror `θ ↦ -θ`, acting on the wavefunctions of the angle. It exchanges the two
eigenvalues `e^{±iθ}` of the holonomy. -/
def mirror : Lp ℂ 2 (windStep τ hτ).μ →L[ℂ] Lp ℂ 2 (windStep τ hτ).μ :=
  (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg neg_preserving).toContinuousLinearMap

theorem mirror_ae (f : Lp ℂ 2 (windStep τ hτ).μ) :
    ⇑(mirror hτ f) =ᵐ[(windStep τ hτ).μ] fun θ => f (-θ) :=
  Lp.coeFn_compMeasurePreserving f neg_preserving

theorem mirror_vec (g : C(𝕋, ℂ)) :
    mirror hτ (ℓ[windStep τ hτ] g) = ℓ[windStep τ hτ] (g.comp negMap) := by
  apply Lp.ext
  filter_upwards [mirror_ae hτ (ℓ[windStep τ hτ] g),
    neg_preserving.quasiMeasurePreserving.ae
      (ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (windStep τ hτ).μ) (𝕜 := ℂ) g),
    ContinuousMap.coeFn_toLp (E := ℂ) (p := 2) (μ := (windStep τ hτ).μ) (𝕜 := ℂ)
      (g.comp negMap)] with θ h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

theorem mirror_fourier (m : ℤ) :
    mirror hτ (ℓ[windStep τ hτ] (fourier m)) = ℓ[windStep τ hτ] (fourier (-m)) := by
  rw [mirror_vec, fourier_comp_neg]

/-- Two bounded operators that agree on the Fourier modes are equal. -/
theorem ext_fourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L₁ L₂ : Lp ℂ 2 (windStep τ hτ).μ →L[ℂ] E)
    (h : ∀ m : ℤ, L₁ (ℓ[windStep τ hτ] (fourier m)) = L₂ (ℓ[windStep τ hτ] (fourier m))) :
    L₁ = L₂ := by
  have e := Abelian.ext_single (L₁.comp (windU τ hτ).toLinearIsometry.toContinuousLinearMap)
    (L₂.comp (windU τ hτ).toLinearIsometry.toContinuousLinearMap) (fun m => by
      show L₁ (windU τ hτ (lp.single 2 m 1)) = L₂ (windU τ hτ (lp.single 2 m 1))
      rw [windU_single, one_smul, h])
  ext v
  obtain ⟨u, rfl⟩ := (windU τ hτ).surjective v
  exact DFunLike.congr_fun e u

theorem mirror_mirror (f : Lp ℂ 2 (windStep τ hτ).μ) : mirror hτ (mirror hτ f) = f := by
  have h := ext_fourier hτ ((mirror hτ).comp (mirror hτ)) (ContinuousLinearMap.id ℂ _)
    fun m => by
      show mirror hτ (mirror hτ (ℓ[windStep τ hτ] (fourier m))) = ℓ[windStep τ hτ] (fourier m)
      rw [mirror_fourier, mirror_fourier, neg_neg]
  exact DFunLike.congr_fun h f

theorem mirror_symm (f g : Lp ℂ 2 (windStep τ hτ).μ) :
    ⟪mirror hτ f, g⟫_ℂ = ⟪f, mirror hτ g⟫_ℂ := by
  have e : ⟪mirror hτ f, mirror hτ (mirror hτ g)⟫_ℂ = ⟪f, mirror hτ g⟫_ℂ :=
    (Lp.compMeasurePreservingₗᵢ ℂ Neg.neg neg_preserving).inner_map_map f (mirror hτ g)
  rw [mirror_mirror] at e
  exact e

/-! ## Odd wavefunctions -/

/-- The projection onto the odd wavefunctions, `(1 - mirror)/2`. -/
def oddPart : Lp ℂ 2 (windStep τ hτ).μ →L[ℂ] Lp ℂ 2 (windStep τ hτ).μ :=
  (1/2 : ℂ) • (ContinuousLinearMap.id ℂ _ - mirror hτ)

theorem oddPart_apply (f : Lp ℂ 2 (windStep τ hτ).μ) :
    oddPart hτ f = (1/2 : ℂ) • (f - mirror hτ f) := rfl

theorem oddPart_fourier (m : ℤ) :
    oddPart hτ (ℓ[windStep τ hτ] (fourier m)) =
      (1/2 : ℂ) • (ℓ[windStep τ hτ] (fourier m) - ℓ[windStep τ hτ] (fourier (-m))) := by
  rw [oddPart_apply, mirror_fourier]

theorem conj_half : conj (1/2 : ℂ) = 1/2 := by
  have h := Complex.conj_ofReal (1/2)
  push_cast at h
  exact h

theorem oddPart_symm (f g : Lp ℂ 2 (windStep τ hτ).μ) :
    ⟪oddPart hτ f, g⟫_ℂ = ⟪f, oddPart hτ g⟫_ℂ := by
  rw [oddPart_apply, oddPart_apply, inner_smul_left, inner_smul_right, inner_sub_left,
    inner_sub_right, mirror_symm, conj_half]

theorem oddPart_adjoint : ContinuousLinearMap.adjoint (oddPart hτ) = oddPart hτ :=
  (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (oddPart_symm hτ)).adjoint_eq

theorem oddPart_norm : ‖oddPart hτ‖ ≤ 1 := by
  have h1 : ‖mirror hτ‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have h2 : ‖ContinuousLinearMap.id ℂ (Lp ℂ 2 (windStep τ hτ).μ)‖ ≤ 1 :=
    ContinuousLinearMap.norm_id_le
  have h3 : ‖(1/2 : ℂ)‖ = 1/2 := by rw [norm_div, norm_one, RCLike.norm_ofNat]
  calc ‖oddPart hτ‖ = ‖(1/2 : ℂ)‖ * ‖ContinuousLinearMap.id ℂ _ - mirror hτ‖ := norm_smul _ _
    _ ≤ ‖(1/2 : ℂ)‖ * (1 + 1) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h2 h1)) (norm_nonneg _)
    _ = 1 := by rw [h3]; norm_num

/-! ## The odd transfer factors -/

/-- The factors `e^{τ/2} e^{-τ m²/2}` of the odd modes, with `0` for `m = 0`. -/
def oddFactor (τ : ℝ) (m : ℤ) : ℝ := if m = 0 then 0 else Real.exp (τ / 2) * fluxWeight τ m

theorem oddFactor_nonneg (τ : ℝ) (m : ℤ) : 0 ≤ oddFactor τ m := by
  unfold oddFactor
  split_ifs
  · exact le_rfl
  · exact (mul_pos (Real.exp_pos _) (fluxWeight_pos τ m)).le

include hτ in
theorem oddFactor_le (m : ℤ) : oddFactor τ m ≤ 1 := by
  unfold oddFactor
  split_ifs with hm
  · exact zero_le_one
  · have h1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := mod_cast (one_le_sq_iff_one_le_abs _).mpr (Int.one_le_abs hm)
    rw [fluxWeight, ← Real.exp_add]
    exact Real.exp_le_one_iff.mpr (by nlinarith)

include hτ in
theorem oddFactor_abs (m : ℤ) : |oddFactor τ m| ≤ 1 :=
  abs_le_one (oddFactor_nonneg τ m) (oddFactor_le hτ m)

/-- The odd transfer factors as an operator, through the Fourier series. -/
def oddStep : Lp ℂ 2 (windStep τ hτ).μ →L[ℂ] Lp ℂ 2 (windStep τ hτ).μ :=
  (windU τ hτ).toLinearIsometry.toContinuousLinearMap.comp
    ((diag (oddFactor τ) (oddFactor_abs hτ)).comp
      (windU τ hτ).symm.toLinearIsometry.toContinuousLinearMap)

theorem oddStep_norm : ‖oddStep hτ‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_one₀ (LinearIsometry.norm_toContinuousLinearMap_le _) (norm_nonneg _) ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_one₀ (diag_norm _ _) (norm_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le _)

theorem oddStep_fourier (m : ℤ) :
    oddStep hτ (ℓ[windStep τ hτ] (fourier m)) =
      ((oddFactor τ m : ℝ) : ℂ) • ℓ[windStep τ hτ] (fourier m) := by
  have h : (windU τ hτ).symm (ℓ[windStep τ hτ] (fourier m)) = lp.single 2 m 1 := by
    rw [LinearIsometryEquiv.symm_apply_eq, windU_single, one_smul]
  show windU τ hτ (diag (oddFactor τ) (oddFactor_abs hτ)
    ((windU τ hτ).symm (ℓ[windStep τ hτ] (fourier m)))) = _
  rw [h, diag_single, map_smul, windU_single, one_smul]

/-- On odd wavefunctions, `e^{τ/2}` times the winding step is the operator of odd factors. -/
theorem step_odd :
    ((Real.exp (τ / 2) : ℝ) : ℂ) • ((windSample τ hτ).T.comp (oddPart hτ)) =
      (oddStep hτ).comp (oddPart hτ) := by
  refine ext_fourier hτ _ _ fun m => ?_
  rw [_root_.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, oddPart_fourier]
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [map_smul, map_sub, T_fourier hτ, T_fourier hτ, map_smul, map_sub, oddStep_fourier,
      oddStep_fourier, oddFactor, oddFactor, if_neg hm, if_neg (neg_ne_zero.mpr hm)]
    push_cast
    module

/-! ## The fermion's transfer step -/

/-- **The fermion's transfer step**: `e^{τ/2}` times the winding step of row 7i, between two
projections onto odd wavefunctions. -/
def fermionStep : Lp ℂ 2 (windStep τ hτ).μ →L[ℂ] Lp ℂ 2 (windStep τ hτ).μ :=
  ((Real.exp (τ / 2) : ℝ) : ℂ) • ((oddPart hτ).comp ((windSample τ hτ).T.comp (oddPart hτ)))

theorem fermionStep_eq :
    fermionStep hτ = (oddPart hτ).comp ((oddStep hτ).comp (oddPart hτ)) := by
  rw [fermionStep, ← ContinuousLinearMap.comp_smul, step_odd]

theorem fermionStep_pos : (fermionStep hτ).IsPositive := by
  have h := (windSample τ hτ).pos.conj_adjoint (oddPart hτ)
  rw [oddPart_adjoint] at h
  exact h.smul_of_nonneg (Complex.zero_le_real.mpr (Real.exp_pos _).le)

theorem fermionStep_norm : ‖fermionStep hτ‖ ≤ 1 := by
  rw [fermionStep_eq]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine mul_le_one₀ (oddPart_norm hτ) (norm_nonneg _) ?_
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  exact mul_le_one₀ (oddStep_norm hτ) (norm_nonneg _) (oddPart_norm hτ)

/-! ## The waves `√2 sin(aθ)` -/

/-- The coefficient `-i/√2`. -/
def cF : ℂ := -Complex.I / Real.sqrt 2

theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt_two_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  positivity

theorem cF_sq : conj cF * cF = 1/2 := by
  rw [cF, map_div₀, map_neg, Complex.conj_I, Complex.conj_ofReal, div_mul_div_comm, neg_neg,
    mul_neg, Complex.I_mul_I, neg_neg, ← pow_two, sqrt_two_sq]

/-- The wave `√2 sin(aθ)`, written with Fourier modes as `-(i/√2)(e^{iaθ} - e^{-iaθ})`. -/
def sineFun (a : ℤ) : C(𝕋, ℂ) := cF • (fourier a - fourier (-a))

theorem sineFun_coe (a : ℤ) (t : ℝ) :
    sineFun a (t : 𝕋) = ((Real.sqrt 2 * Real.sin (a * t) : ℝ) : ℂ) := by
  have hπ : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have e1 : fourier a (t : 𝕋) = Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    rw [div_eq_iff hπ]
    ring
  have e2 : fourier (-a) (t : 𝕋) = Complex.exp ((-((a * t : ℝ) : ℂ)) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    rw [div_eq_iff hπ]
    ring
  rw [sineFun, ContinuousMap.smul_apply, ContinuousMap.sub_apply, e1, e2, smul_eq_mul, cF,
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
    sine hτ a = cF • (ℓ[windStep τ hτ] (fourier a) - ℓ[windStep τ hτ] (fourier (-a))) := by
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

theorem inner_fourier (a b : ℤ) :
    ⟪ℓ[windStep τ hτ] (fourier a), ℓ[windStep τ hτ] (fourier b)⟫_ℂ = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_fourier (T := 2 * π)) a b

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
  · rw [if_pos (show (i : ℤ) + 1 = (j : ℤ) + 1 by rw [h]), if_pos h]
  · rw [if_neg (show ¬((i : ℤ) + 1 = (j : ℤ) + 1) by omega), if_neg h]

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

/-! ## The Wilson-loop probes -/

/-- The Wilson loop in the field `x` of a holonomy with eigenvalues `e^{±iθ}`:
`(1 + cos x cos θ)/2`. -/
def fprobeMap : C(ℝ × 𝕋, ℝ) :=
  ⟨fun p => (1 + Real.cos p.1 * (AddCircle.toCircle p.2 : ℂ).re) / 2, by
    have h1 : Continuous fun p : ℝ × 𝕋 => (AddCircle.toCircle p.2 : ℂ) :=
      continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp continuous_snd)
    exact (continuous_const.add ((Real.continuous_cos.comp continuous_fst).mul
      (Complex.continuous_re.comp h1))).div_const 2⟩

def fprobe (x : ℝ) : C(𝕋, ℝ) := fprobeMap.curry x

theorem fprobe_apply (x : ℝ) (θ : 𝕋) :
    fprobe x θ = (1 + Real.cos x * (AddCircle.toCircle θ : ℂ).re) / 2 := rfl

theorem fprobe_cont : Continuous fprobe := fprobeMap.curry.continuous

theorem fprobe_unit (x : ℝ) (θ : 𝕋) : 0 ≤ fprobe x θ ∧ fprobe x θ ≤ 1 := by
  have h1 := Complex.abs_re_le_norm (AddCircle.toCircle θ : ℂ)
  rw [Circle.norm_coe] at h1
  have h3 : |Real.cos x * (AddCircle.toCircle θ : ℂ).re| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (Real.abs_cos_le_one x) (abs_nonneg _) h1
  rw [fprobe_apply]
  constructor <;> linarith [(abs_le.mp h3).1, (abs_le.mp h3).2]

theorem fprobe_fourier (x : ℝ) (m : ℤ) :
    cplx (fprobe x) * fourier m = (1/2 : ℂ) • fourier m +
      ((Real.cos x : ℂ) / 4) • (fourier (m + 1) + fourier (m - 1)) := by
  ext θ
  have h1 : fourier (m + 1) θ = fourier m θ * (AddCircle.toCircle θ : ℂ) := by
    rw [fourier_add, fourier_one]
  have h2 : fourier (m - 1) θ = fourier m θ * conj (AddCircle.toCircle θ : ℂ) := by
    rw [sub_eq_add_neg, fourier_add, fourier_neg, fourier_one]
  simp only [ContinuousMap.mul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
    smul_eq_mul, h1, h2]
  change (((1 + Real.cos x * (AddCircle.toCircle θ : ℂ).re) / 2 : ℝ) : ℂ) * fourier m θ = _
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.re_eq_add_conj]
  push_cast
  ring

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

/-! ## The method of images -/

theorem oddPart_step :
    (oddPart hτ).comp (windSample τ hτ).T = (windSample τ hτ).T.comp (oddPart hτ) := by
  refine ext_fourier hτ _ _ fun m => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, T_fourier hτ, map_smul,
    oddPart_fourier, map_smul, map_sub, T_fourier hτ, T_fourier hτ, fluxWeight_neg]
  module

theorem oddPart_oddPart : (oddPart hτ).comp (oddPart hτ) = oddPart hτ := by
  refine ext_fourier hτ _ _ fun m => ?_
  rw [ContinuousLinearMap.comp_apply, oddPart_fourier, map_smul, map_sub, oddPart_fourier,
    oddPart_fourier, neg_neg]
  module

/-- **The method of images.** The fermion's step is `e^{τ/2}` times the winding step of row 7i,
applied to the odd part of the wavefunction. -/
theorem fermionStep_images :
    fermionStep hτ = ((Real.exp (τ / 2) : ℝ) : ℂ) • ((windSample τ hτ).T.comp (oddPart hτ)) := by
  rw [fermionStep, ← ContinuousLinearMap.comp_assoc, oddPart_step, ContinuousLinearMap.comp_assoc,
    oddPart_oddPart]

theorem oddPart_vec (g : C(𝕋, ℂ)) :
    oddPart hτ (ℓ[windStep τ hτ] g) = ℓ[windStep τ hτ] ((1/2 : ℂ) • (g - g.comp negMap)) := by
  rw [oddPart_apply, mirror_vec, map_smul, map_sub]

theorem fermionStep_vec (g : C(𝕋, ℂ)) :
    fermionStep hτ (ℓ[windStep τ hτ] g) = (((Real.exp (τ / 2) : ℝ) : ℂ) * ((eig τ 0 : ℝ) : ℂ)⁻¹) •
      ℓ[windStep τ hτ] (kfun (windStep τ hτ)
        (ℓ[windStep τ hτ] ((1/2 : ℂ) • (g - g.comp negMap)))) := by
  rw [fermionStep_images, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    oddPart_vec]
  change ((Real.exp (τ / 2) : ℝ) : ℂ) • (((eig τ 0 : ℝ) : ℂ)⁻¹ • op (windStep τ hτ) _) = _
  rw [op_apply, smul_smul]

/-- **The fermion's propagator is the winding propagator minus its mirror image.** Applied to a
continuous wavefunction `g`, the fermion's step integrates `g` against
`(K(θ, θ') - K(θ, -θ'))/2`, where `K` is the winding kernel of row 7i. -/
theorem kfun_odd (g : C(𝕋, ℂ)) (θ : 𝕋) :
    kfun (windStep τ hτ) (ℓ[windStep τ hτ] ((1/2 : ℂ) • (g - g.comp negMap))) θ =
      ∫ θ', ((((windStep τ hτ).K θ θ' - (windStep τ hτ).K θ (-θ')) / 2 : ℝ) : ℂ) * g θ'
        ∂(windStep τ hτ).μ := by
  have hK : Continuous fun y => ((windStep τ hτ).K θ y : ℂ) :=
    Complex.continuous_ofReal.comp
      ((windStep τ hτ).cont.comp (continuous_const.prodMk continuous_id))
  have hK' : Continuous fun y : 𝕋 => ((windStep τ hτ).K θ (-y) : ℂ) := hK.comp continuous_neg
  have i1 : Integrable (fun y => ((windStep τ hτ).K θ y : ℂ) * g y) (windStep τ hτ).μ :=
    (hK.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i2 : Integrable (fun y => ((windStep τ hτ).K θ y : ℂ) * g (-y)) (windStep τ hτ).μ :=
    (hK.mul (g.continuous.comp continuous_neg)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have i3 : Integrable (fun y => ((windStep τ hτ).K θ (-y) : ℂ) * g y) (windStep τ hτ).μ :=
    (hK'.mul g.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have e : ∫ y, ((windStep τ hτ).K θ y : ℂ) * g (-y) ∂(windStep τ hτ).μ =
      ∫ y, ((windStep τ hτ).K θ (-y) : ℂ) * g y ∂(windStep τ hτ).μ := by
    have h := integral_neg_eq_self (fun y => ((windStep τ hτ).K θ (-y) : ℂ) * g y) μ𝕋
    simp only [neg_neg] at h
    exact h
  rw [kfun_vec]
  calc ∫ y, ((windStep τ hτ).K θ y : ℂ) * ((1/2 : ℂ) • (g - g.comp negMap)) y ∂(windStep τ hτ).μ
      = ∫ y, (1/2 : ℂ) * (((windStep τ hτ).K θ y : ℂ) * g y -
          ((windStep τ hτ).K θ y : ℂ) * g (-y)) ∂(windStep τ hτ).μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        show ((windStep τ hτ).K θ y : ℂ) * ((1/2 : ℂ) * (g y - g (-y))) = _
        ring
    _ = (1/2 : ℂ) * (∫ y, ((windStep τ hτ).K θ y : ℂ) * g y ∂(windStep τ hτ).μ -
          ∫ y, ((windStep τ hτ).K θ y : ℂ) * g (-y) ∂(windStep τ hτ).μ) := by
        rw [integral_const_mul, integral_sub i1 i2]
    _ = (1/2 : ℂ) * (∫ y, ((windStep τ hτ).K θ y : ℂ) * g y ∂(windStep τ hτ).μ -
          ∫ y, ((windStep τ hτ).K θ (-y) : ℂ) * g y ∂(windStep τ hτ).μ) := by rw [e]
    _ = ∫ y, (1/2 : ℂ) * (((windStep τ hτ).K θ y : ℂ) * g y -
          ((windStep τ hτ).K θ (-y) : ℂ) * g y) ∂(windStep τ hτ).μ := by
        rw [integral_const_mul, integral_sub i1 i3]
    _ = _ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        push_cast
        ring

end Dictionary
end
end Theory.EuclideanWord.Fermion
