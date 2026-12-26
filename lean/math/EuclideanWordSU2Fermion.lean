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

theorem fourier_comp_neg (m : ℤ) : (AddCircle.fourier m).comp negMap = AddCircle.fourier (-m) := by
  ext θ
  show AddCircle.fourier m (-θ) = AddCircle.fourier (-m) θ
  rw [AddCircle.fourier_apply, AddCircle.fourier_apply, smul_neg, neg_smul]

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
    mirror hτ (ℓ[windStep τ hτ] (AddCircle.fourier m)) = ℓ[windStep τ hτ] (AddCircle.fourier (-m)) := by
  rw [mirror_vec, fourier_comp_neg]

/-- Two bounded operators that agree on the Fourier modes are equal. -/
theorem ext_fourier {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L₁ L₂ : Lp ℂ 2 (windStep τ hτ).μ →L[ℂ] E)
    (h : ∀ m : ℤ, L₁ (ℓ[windStep τ hτ] (AddCircle.fourier m)) = L₂ (ℓ[windStep τ hτ] (AddCircle.fourier m))) :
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
      show mirror hτ (mirror hτ (ℓ[windStep τ hτ] (AddCircle.fourier m))) = ℓ[windStep τ hτ] (AddCircle.fourier m)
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
    oddPart hτ (ℓ[windStep τ hτ] (AddCircle.fourier m)) =
      (1/2 : ℂ) • (ℓ[windStep τ hτ] (AddCircle.fourier m) - ℓ[windStep τ hτ] (AddCircle.fourier (-m))) := by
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
    oddStep hτ (ℓ[windStep τ hτ] (AddCircle.fourier m)) =
      ((oddFactor τ m : ℝ) : ℂ) • ℓ[windStep τ hτ] (AddCircle.fourier m) := by
  have h : (windU τ hτ).symm (ℓ[windStep τ hτ] (AddCircle.fourier m)) = lp.single 2 m 1 := by
    rw [LinearIsometryEquiv.symm_apply_eq, windU_single, one_smul]
  show windU τ hτ (diag (oddFactor τ) (oddFactor_abs hτ)
    ((windU τ hτ).symm (ℓ[windStep τ hτ] (AddCircle.fourier m)))) = _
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
      oddStep_fourier, oddFactor, oddFactor, ite_eq_right hm, ite_eq_right (neg_ne_zero.mpr hm)]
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

theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem sqrt_two_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]
  positivity

theorem inner_fourier (a b : ℤ) :
    ⟪ℓ[windStep τ hτ] (AddCircle.fourier a), ℓ[windStep τ hτ] (AddCircle.fourier b)⟫_ℂ = if a = b then 1 else 0 :=
  orthonormal_iff_ite.mp (AddCircle.orthonormal_fourier (T := 2 * π)) a b

end Odd

/-! ## The Wilson-loop probes -/

/-- The Wilson loop in the field `x` of a holonomy with eigenvalues `e^{±iθ}`:
`(1 + cos x cos θ)/2`. -/
def fprobeMap : C(ℝ × 𝕋, ℝ) :=
  ⟨fun p => (1 + Real.cos p.1 * (AddCircle.toCircle p.2 : ℂ).re) / 2, by
    have h1 : Continuous fun p : ℝ × 𝕋 => (AddCircle.toCircle p.2 : ℂ) :=
      continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp continuous_snd)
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
    cplx (fprobe x) * AddCircle.fourier m = (1/2 : ℂ) • AddCircle.fourier m +
      ((Real.cos x : ℂ) / 4) • (AddCircle.fourier (m + 1) + AddCircle.fourier (m - 1)) := by
  ext θ
  have h1 : AddCircle.fourier (m + 1) θ = AddCircle.fourier m θ * (AddCircle.toCircle θ : ℂ) := by
    rw [AddCircle.fourier_add, AddCircle.fourier_one]
  have h2 : AddCircle.fourier (m - 1) θ = AddCircle.fourier m θ * conj (AddCircle.toCircle θ : ℂ) := by
    rw [sub_eq_add_neg, AddCircle.fourier_add, AddCircle.fourier_neg, AddCircle.fourier_one]
  simp only [mul_apply, add_apply, smul_apply,
    smul_eq_mul, h1, h2]
  change (((1 + Real.cos x * (AddCircle.toCircle θ : ℂ).re) / 2 : ℝ) : ℂ) * AddCircle.fourier m θ = _
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul,
    Complex.re_eq_add_conj]
  push_cast
  ring

section Dictionary
variable {τ : ℝ} (hτ : 0 < τ)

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
