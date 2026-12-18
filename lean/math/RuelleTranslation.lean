import math.RuelleLocality
import math.TranslationSpectrum

/-!
# Translations and spectral support in the vacuum sector

Use scalar spectral measures. The origin in the joint spectrum gives
exactly the translation-invariant subspace. Spatially translating a
state preserves its complete momentum distribution.
-/
namespace Theory.Ruelle
open MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace
noncomputable section

structure World (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  D : TranslationSpectrum.Data Event H
  frame : Event ≃ₗ[ℝ] StrongDual ℝ Event
  Ω : H
  unit : ‖Ω‖ = 1
  fixed : ∀ L, D.T L Ω = Ω
  unique : ∀ x, (∀ L, D.T L x = x) → ∃ c : ℂ, x = c • Ω

namespace World
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (W : World H)

def U (a : Event) := W.D.T (W.frame a)
def spec (x : H) := (W.D.μ x).support
def spectrum : Set Event := ⋃ x, W.spec x

theorem add (a b : Event) (x : H) : W.U (a+b) x = W.U a (W.U b x) := by
  rw [U, map_add, W.D.add]
  rfl

@[simp] theorem zero (x : H) : W.U 0 x = x := by rw [U, map_zero, W.D.zero]

@[simp] theorem cancel (a : Event) (x : H) : W.U (-a) (W.U a x) = x := by
  rw [← W.add, neg_add_cancel, zero]

@[simp] theorem back (a : Event) (x : H) : W.U a (W.U (-a) x) = x := by
  rw [← W.add, add_neg_cancel, zero]

@[simp] theorem vacuum (a : Event) : W.U a W.Ω = W.Ω := W.fixed _

theorem support_vacuum : W.spec W.Ω ⊆ {0} := by
  have e : W.D.μ W.Ω = (W.D.μ W.Ω).map (fun _ => (0 : Event)) := by
    apply Measure.ext_of_charFunDual
    funext L
    have h : charFunDual (W.D.μ W.Ω) L = charFunDual (W.D.μ W.Ω) 0 := by
      rw [W.D.spectral, W.D.spectral, W.fixed, W.fixed]
    rw [h, charFunDual_apply, charFunDual_apply, integral_map measurable_const.aemeasurable]
    · simp
    · exact (show Continuous (fun x => Complex.exp (↑(L x) * Complex.I)) by
        fun_prop).aestronglyMeasurable
  apply Measure.support_subset_of_isClosed isClosed_singleton
  rw [e]
  rw [mem_ae_iff, Measure.map_apply measurable_const (measurableSet_singleton _).compl]
  simp

theorem support_ne {x : H} (hx : x ≠ 0) : (W.spec x).Nonempty := by
  apply Measure.nonempty_support
  intro h
  have hz := W.D.mass x
  rw [h] at hz
  simp [Measure.real_def] at hz
  exact (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx)) hz.symm

theorem translate_spec (a : Event) (x : H) : W.spec (W.U a x) = W.spec x := by
  have h : W.D.μ (W.U a x) = W.D.μ x := by
    apply Measure.ext_of_charFunDual
    funext L
    rw [W.D.spectral, W.D.spectral, U, ← W.D.add, add_comm, W.D.add,
      LinearIsometryEquiv.inner_map_map]
  rw [spec, spec, h]

theorem only_vacuum {x : H} (h : W.spec x ⊆ {0}) : ∃ c : ℂ, x = c • W.Ω := by
  apply W.unique
  intro L
  have e : ⟪x, W.D.T L x⟫_ℂ = ⟪x,x⟫_ℂ := by
    have he : charFunDual (W.D.μ x) L = charFunDual (W.D.μ x) 0 := by
      rw [charFunDual_apply, charFunDual_apply]
      apply integral_congr_ae
      filter_upwards [Measure.support_mem_ae (μ := W.D.μ x)] with p hp
      have hp' : p = 0 := h hp
      simp [hp']
    rwa [W.D.spectral, W.D.spectral, W.D.zero] at he
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply (sq_eq_zero_iff).mp
  rw [norm_sub_sq (𝕜 := ℂ), e, inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map]
  ring

def shift (a : Event) (A : Op H) : Op H :=
  (W.U a).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (W.U (-a)).toContinuousLinearEquiv.toContinuousLinearMap)

theorem shift_eval (a : Event) (A : Op H) (x : H) :
    W.shift a A x = W.U a (A (W.U (-a) x)) := rfl

theorem shift_le (a : Event) (A : Op H) : ‖W.shift a A‖ ≤ ‖A‖ := by
  apply (W.shift a A).opNorm_le_bound (norm_nonneg _)
  intro x
  rw [shift_eval, LinearIsometryEquiv.norm_map]
  simpa only [LinearIsometryEquiv.norm_map] using A.le_opNorm (W.U (-a) x)

theorem shift_sub (a : Event) (A B : Op H) :
    W.shift a A - W.shift a B = W.shift a (A-B) := by
  ext x
  simp [shift_eval]

end World
end
end Theory.Ruelle
