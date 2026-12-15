import FromAxioms.TranslationAlgebra

/-!
# The unbounded momentum coordinates on the compact spectrum

The inverse Cayley coordinate is a ratio b/r. Stone uniqueness identifies
the wave at every point where the denominator is nonzero. The measure
argument will remove the zero set, so no boundedness of momentum is needed.
-/
namespace FromAxioms.TranslationCoordinates

open Stone StoneSpectral StoneMultiplier TranslationAlgebra Complex
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (T : Action E) (L : Parameter)

theorem circle_norm (u : Spectrum T) : ‖circle T L u‖ = 1 := by
  have e : star (circle T L) * circle T L = 1 := by
    apply faithful T
    rw [map_mul, map_star, circle_at, map_one]
    exact (StoneCayley.unitary_op _).1
  have h := congrArg (fun f : C(Spectrum T, ℂ) => ‖f u‖) e
  simp only [ContinuousMap.mul_apply, ContinuousMap.star_apply, norm_mul, norm_star,
    ContinuousMap.one_apply, norm_one] at h
  nlinarith [norm_nonneg (circle T L u)]

def r : C(Spectrum T, ℂ) := (2 * I)⁻¹ • (1 - circle T L)
def b : C(Spectrum T, ℂ) := (2 : ℂ)⁻¹ • (1 + circle T L)

abbrev H := generator (axis T L)

theorem first (x : (H T L).domain) :
    calculus T (r T L) (H T L x + I • x.val) = x.val := by
  unfold r H
  rw [map_smul, map_sub, map_one, circle_at, smul_apply, sub_apply,
    one_apply_eq_self, StoneCayley.apply]
  rw [show generator (axis T L) x + I • x.val - (generator (axis T L) x - I • x.val) =
      (2 * I) • x.val by rw [mul_smul, two_smul]; abel,
    inv_smul_smul₀ (mul_ne_zero two_ne_zero I_ne_zero)]

theorem second (x : (H T L).domain) :
    calculus T (b T L) (H T L x + I • x.val) = H T L x := by
  unfold b H
  rw [map_smul, map_add (calculus T), map_one, circle_at, smul_apply,
    add_apply, one_apply_eq_self, StoneCayley.apply]
  rw [show generator (axis T L) x + I • x.val + (generator (axis T L) x - I • x.val) =
      (2 : ℂ) • generator (axis T L) x by rw [two_smul]; abel,
    inv_smul_smul₀ two_ne_zero]

open scoped CStarAlgebra in
def model : Model (Spectrum T) E where
  calcOp := calculus T
  cont := map_continuous _
  r := r T L
  b := b T L
  real u := StoneConverse.circle_real (circle T L u) (circle_norm T L u)
  dense := (Stone.dense (axis T L)).mono (by
    intro x hx
    exact ⟨H T L ⟨x,hx⟩ + I • x, first T L ⟨x,hx⟩⟩)

theorem original : flow (model T L) = axis T L :=
  StoneConverse.flow_unique _ _ (realizes _ (self_adjoint (axis T L)) fun x =>
    ⟨H T L x + I • x.val, first T L x, second T L x⟩)

theorem regularized (t : ℝ) :
    wave T ((-t) • L) * r T L = mode (r T L) (b T L) t := by
  apply faithful T
  rw [map_mul, wave_at]
  ext x
  change (axis T L).U t (R (model T L) x) = P (model T L) t x
  rw [← original T L]
  exact on_range (model T L) t x

def frequency (u : Spectrum T) : ℝ := (b T L u / r T L u).re

theorem phase (t : ℝ) (u : Spectrum T) (h : r T L u ≠ 0) :
    wave T (t • L) u = exp (↑(t * frequency T L u) * I) := by
  have e := congrArg (fun f : C(Spectrum T, ℂ) => f u) (regularized T L (-t))
  simp only [neg_neg, ContinuousMap.mul_apply, mode, ContinuousMap.coe_mk, value] at e
  apply mul_right_cancel₀ h
  rw [e, mul_comm (r T L u)]
  unfold frequency
  rw [ofReal_mul, ofReal_neg]
  congr 2
  ring

theorem wave_add (K : Parameter) : wave T (L+K) = wave T L * wave T K := by
  apply faithful T
  rw [map_mul, wave_at, wave_at, wave_at, unit_add]

end
end FromAxioms.TranslationCoordinates
