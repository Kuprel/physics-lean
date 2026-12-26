import Mathlib
import math.Irreducible

/-!
# Energy of commuting local operations across a null cut

Following the energy identity of Faulkner (arXiv:2611.11920, Lemma 6),
use only the first moment of the translation generator. A finite
first moment differentiates the scalar matrix element at zero.
There is no derivative assumption on the translated vector.

U acts on the right and V on the left. Positive translations move the
right algebra into itself. This makes the mixed difference of four
translation amplitudes an inner product of two small increments.
-/
namespace Theory.CutEntropy
open Filter Topology
open scoped ComplexInnerProductSpace
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

abbrev UnitaryOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  H ≃ₗᵢ[ℂ] H

def amp (W : UnitaryOp H) (x : H) := ⟪x,W x⟫

def shift (W U : UnitaryOp H) (x : H) := W (U.symm (W.symm x))

theorem shifted (W U : UnitaryOp H) (x : H) :
    ⟪shift W U (U x),W x⟫ = amp W (U x) := by
  unfold shift amp
  rw [LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm,LinearIsometryEquiv.inner_map_eq_flip,
    LinearIsometryEquiv.symm_symm]

theorem mixed (W U V : UnitaryOp H) (x : H)
    (hu : Function.Commute U V) (ht : Function.Commute (shift W U) V) :
    amp W (U (V x)) - amp W (V x) - (amp W (U x) - amp W x) =
    ⟪shift W U (U x)-x,V.symm (W (V x))-W x⟫ := by
  rw [inner_sub_right,inner_sub_left,inner_sub_left,shifted,←
    LinearIsometryEquiv.inner_map_eq_flip,← LinearIsometryEquiv.inner_map_eq_flip,
    ← ht,← hu,shifted]
  rfl

theorem diff_bound (W U V : UnitaryOp H) (x : H)
    (hu : Function.Commute U V) (ht : Function.Commute (shift W U) V) :
    |(amp W (U (V x)) - amp W (V x) - (amp W (U x) - amp W x)).im| ≤
      ‖W (U x)-U x‖^2 + ‖W (V x)-V x‖^2 + 2*‖W x-x‖^2 := by
  rw [mixed W U V x hu ht]
  refine (Complex.abs_im_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  have h₁ : ‖shift W U (U x)-x‖ ≤ ‖W (U x)-U x‖ + ‖W x-x‖ := by
    have he := dist_triangle (shift W U (U x)) (W x) x
    rw [shift,W.isometry.dist_eq,← U.isometry.dist_eq (U.symm _) x,
      U.apply_symm_apply,← W.isometry.dist_eq (W.symm _) (U x),W.apply_symm_apply,
      dist_comm (U x)] at he
    simpa only [dist_eq_norm,shift] using he
  have h₂ : ‖V.symm (W (V x))-W x‖ ≤ ‖W (V x)-V x‖ + ‖W x-x‖ := by
    have he := dist_triangle (V.symm (W (V x))) x (W x)
    rw [← V.isometry.dist_eq (V.symm _) x,V.apply_symm_apply,dist_comm x (W x)] at he
    simpa only [dist_eq_norm] using he
  refine (mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)).trans ?_
  nlinarith only [sq_nonneg (‖W (U x)-U x‖ - ‖W x-x‖),
    sq_nonneg (‖W (V x)-V x‖ - ‖W x-x‖),sq_nonneg (‖W (U x)-U x‖ - ‖W (V x)-V x‖)]
/-- The first moment of the generator for translations exp(i t P).
The real derivative vanishes and the imaginary derivative gives the
expectation of P. -/
structure Energy (Z : ℝ → UnitaryOp H) (x : H) (E : ℝ) : Prop where
  re : HasDerivAt (fun t => (amp (Z t) x).re) 0 0
  im : HasDerivAt (fun t => (amp (Z t) x).im) E 0

variable {Z : ℝ → UnitaryOp H} {x : H} {E F G K : ℝ}

theorem Energy.square (h : Energy Z x E) :
    HasDerivAt (fun t => ‖Z t x-x‖^2) 0 0 := by
  have he := (((h.re.const_mul 2).const_sub (‖x‖^2)).add_const (‖x‖^2))
  have eq (t) : ‖Z t x-x‖^2 = ‖x‖^2 - 2*(amp (Z t) x).re + ‖x‖^2 := by
    rw [norm_sub_rev,norm_sub_sq (𝕜:=ℂ),LinearIsometryEquiv.norm_map]
    rfl
  simpa only [eq,mul_zero,neg_zero] using! he

theorem Energy.add (h : Energy Z x E) {U V : UnitaryOp H}
    (hu : Energy Z (U x) F) (hv : Energy Z (V x) G) (hw : Energy Z (U (V x)) K)
    (zero : ∀ y, Z 0 y = y)
    (comm : Function.Commute U V)
    (locality : ∀ t, 0 ≤ t → Function.Commute (shift (Z t) U) V) :
    F + G = K + E := by
  let f := fun t => (amp (Z t) (U (V x)) - amp (Z t) (V x) -
    (amp (Z t) (U x) - amp (Z t) x)).im
  let g := fun t => ‖Z t (U x)-U x‖^2 + ‖Z t (V x)-V x‖^2 + 2*‖Z t x-x‖^2
  have hf : HasDerivAt f (K-G-(F-E)) 0 := by
    simpa only [f,Complex.sub_im] using! (hw.im.sub hv.im).sub (hu.im.sub h.im)
  have hg : HasDerivAt g 0 0 := by
    simpa only [g,mul_zero,add_zero] using! (hu.square.add hv.square).add (h.square.const_mul 2)
  have h0 : f 0 = 0 := by simp [f,amp,zero]
  have g0 : g 0 = 0 := by simp [g,zero]
  have hlim := hf.tendsto_slope_zero_right.abs
  have glim := hg.tendsto_slope_zero_right
  have hs : |K-G-(F-E)| ≤ 0 := by
    refine le_of_tendsto_of_tendsto hlim glim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 ≤ t := le_of_lt ht
    simp only [zero_add,smul_eq_mul,h0,g0,sub_zero,abs_mul,abs_of_nonneg (inv_nonneg.mpr ht')]
    exact mul_le_mul_of_nonneg_left (diff_bound _ _ _ _ comm (locality t ht')) (inv_nonneg.mpr ht')
  linarith [abs_nonpos_iff.mp hs]
end
end Theory.CutEntropy
