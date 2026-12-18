import math.ComponentReadings
import math.PulseCausality

/-!
# Paired controls from the two quadratures of a local pulse

The calibration tests finite pulse strengths on the common domain.
A quadratic bound on the error gives the first derivative at zero.
-/
namespace Theory
noncomputable section
open Filter Topology Asymptotics TensorProduct PulseStatistics LocalPairs
  LabInterference ObserverSpectrum LaboratoryLimit LocalVacuum
  QuantumTheory QubitFromModel

namespace PairReadings
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two readings are the real and imaginary parts of the interference
residual with the no-pulse fringe subtracted. -/
def scan (S : Gates E) (B : Module.End ℂ E) : Prop :=
  ∃ U : ℝ → E ≃ₗ[ℂ] E, (∀ t, U t ∈ S) ∧ U 0 = LinearEquiv.refl ℂ E ∧
  ∀ x y, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    let r := inner ℂ x (U t y) - inner ℂ x y - t • inner ℂ x (B y)
    |r.re| ≤ C * t^2 ∧ |r.im| ≤ C * t^2

/-- A single complex remainder estimate controls both quadratures.
It also fixes the pulse at zero, so the idle setting need not be specified. -/
def quadratic (S : Gates E) (B : Module.End ℂ E) : Prop :=
  ∃ U : ℝ → ↥S, ∀ x y, ∃ C : ℝ, ∀ᶠ t in 𝓝 (0:ℝ),
    ‖inner ℂ x ((U t).val y) - inner ℂ x y - t • inner ℂ x (B y)‖ ≤ C * t^2

theorem quadratic_iff {S : Gates E} {B : Module.End ℂ E} : quadratic S B ↔ scan S B := by
  constructor
  · rintro ⟨U,h⟩
    refine ⟨fun t => (U t).val,fun t => (U t).property,?_,?_⟩
    · ext y
      apply ext_inner_left ℂ
      intro x
      obtain ⟨C,r⟩ := h x y
      simpa [sub_eq_zero] using r.self_of_nhds
    intro x y
    obtain ⟨C,r⟩ := h x y
    refine ⟨C,?_⟩
    filter_upwards [r] with t ht
    exact ⟨(Complex.abs_re_le_norm _).trans ht,(Complex.abs_im_le_norm _).trans ht⟩
  · rintro ⟨U,hU,_,h⟩
    refine ⟨fun t => ⟨U t,hU t⟩,fun x y => ?_⟩
    obtain ⟨C,r⟩ := h x y
    refine ⟨C+C,?_⟩
    filter_upwards [r] with t ht
    rw [add_mul]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ht.1 ht.2)

theorem first_variation {S : Gates E} {B : Module.End ℂ E} (h : scan S B) : pulse S B := by
  obtain ⟨U,mem,id,read⟩ := h
  refine ⟨U,mem,id,fun x y => ?_⟩
  obtain ⟨C,bound⟩ := read x y
  rw [hasDerivAt_iff_isLittleO]
  simp only [sub_zero,id,LinearEquiv.refl_apply]
  apply IsBigO.trans_isLittleO _ (isLittleO_pow_id (by decide : 1 < 2))
  refine isBigO_iff.mpr ⟨C+C,?_⟩
  filter_upwards [bound] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t),add_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ht.1 ht.2)

end PairReadings
end
end Theory
