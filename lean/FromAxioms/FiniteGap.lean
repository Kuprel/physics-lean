import Mathlib

/-!
# From a finite stable quadratic sector to its elimination scale

Shift the vacuum energy to zero. the energy bound bounds the quadratic form from
below, but zero modes can remain. Retain the kernel. On its orthogonal
complement derive strict positivity, a uniform positive gap and an
inverse with a quantitative bound. No spectrum is supplied. The inverse
construction also works for any continuous coercive operator on a Hilbert
space, by the Lax–Milgram theorem.
-/
namespace FromAxioms.FiniteGap
open Metric
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Stable (B : E →ₗ[ℝ] E) : Prop where
  symmetric : B.IsSymmetric
  floor : ∀ x, 0 ≤ inner ℝ (B x) x

variable (B : E →ₗ[ℝ] E) (h : Stable B)

include h in
theorem zero_cost (x : E) : inner ℝ (B x) x = 0 ↔ B x = 0 := by
  refine ⟨fun hx => ?_,fun he => by rw [he,inner_zero_left]⟩
  apply ext_inner_right ℝ
  intro y
  rw [inner_zero_left]
  by_contra hn
  let t := (-inner ℝ (B y) y - 1) / (2 * inner ℝ (B x) y)
  have he : t * (2 * inner ℝ (B x) y) = -inner ℝ (B y) y - 1 :=
    div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hn)
  have hm := h.floor (t • x + y)
  rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    hx,h.symmetric y x,real_inner_comm (B x) y] at hm
  linarith

abbrev Massive := ↥(LinearMap.ker B)ᗮ

include h in
theorem preserves (x : E) : B x ∈ (LinearMap.ker B)ᗮ := by
  rw [Submodule.mem_orthogonal]
  intro y hy
  rw [← h.symmetric y x,LinearMap.mem_ker.mp hy,inner_zero_left]

def heavy : Massive B →ₗ[ℝ] Massive B :=
  B.restrict fun x _ => preserves B h x

include h in
theorem strict (x : Massive B) (hne : x ≠ 0) :
    0 < inner ℝ (heavy B h x) x := by
  apply (h.floor x).lt_of_ne
  intro he
  have hz := (zero_cost B h x).mp he.symm
  have e := ((LinearMap.ker B).mem_orthogonal x.val).mp x.property
    x.val (LinearMap.mem_ker.mpr hz)
  exact hne (Subtype.ext (inner_self_eq_zero.mp e))

theorem compact_gap [FiniteDimensional ℝ E] (D : E →ₗ[ℝ] E) (pos : ∀ x, x ≠ 0 → 0 < inner ℝ (D x) x) :
    ∃ d : ℝ, 0 < d ∧ ∀ x, d * ‖x‖^2 ≤ inner ℝ (D x) x := by
  by_cases ne : (sphere (0:E) 1).Nonempty
  · obtain ⟨u,hu,minimal⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn ne
      (D.continuous_of_finiteDimensional.inner (𝕜 := ℝ) continuous_id).continuousOn
    refine ⟨_,pos u (by rintro rfl; simp at hu),fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hp := norm_pos_iff.mpr hx
    have hm : ‖x‖⁻¹ • x ∈ sphere (0:E) 1 := by
      simp [norm_smul,hp.ne']
    have ht : inner ℝ (D u) u ≤ inner ℝ (D (‖x‖⁻¹ • x)) (‖x‖⁻¹ • x) := minimal hm
    rw [map_smul,real_inner_smul_left,real_inner_smul_right] at ht
    field_simp at ht
    exact ht
  · refine ⟨1,one_pos,fun x => ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    have hp := norm_pos_iff.mpr hx
    exact (ne ⟨‖x‖⁻¹ • x,by simp [norm_smul,hp.ne']⟩).elim

structure Gap (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  D : E →ₗ[ℝ] E
  d : ℝ
  positive : 0 < d
  bound : ∀ x, d * ‖x‖^2 ≤ inner ℝ (D x) x

def sector [FiniteDimensional ℝ E] : Gap (Massive B) where
  D := heavy B h
  d := (compact_gap _ (strict B h)).choose
  positive := (compact_gap _ (strict B h)).choose_spec.1
  bound := (compact_gap _ (strict B h)).choose_spec.2

namespace Gap
variable (G : Gap E)

theorem estimate (x : E) : G.d * ‖x‖ ≤ ‖G.D x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  rw [mul_assoc,← sq]
  have h := norm_inner_le_norm (𝕜 := ℝ) (G.D x) x
  rw [Real.norm_eq_abs] at h
  exact (G.bound x).trans ((le_abs_self _).trans h)

theorem injective : Function.Injective G.D := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have e := G.estimate x
  rw [hx,norm_zero] at e
  exact (mul_pos G.positive (norm_pos_iff.mpr hn)).not_ge e

/-- Finite sectors have both properties automatically. -/
class Regular : Prop where
  complete : CompleteSpace E
  continuous : Continuous G.D

instance finite [FiniteDimensional ℝ E] : G.Regular :=
  ⟨FiniteDimensional.complete ℝ E,G.D.continuous_of_finiteDimensional⟩

variable [reg : G.Regular]

def form : E →L[ℝ] E →L[ℝ] ℝ :=
  (innerSL ℝ).comp (⟨G.D,reg.continuous⟩ : E →L[ℝ] E)

theorem coercive : IsCoercive G.form := by
  refine ⟨G.d,G.positive,fun x => ?_⟩
  rw [mul_assoc,← sq]
  exact G.bound x

def equiv : E ≃L[ℝ] E :=
  let _ := reg.complete
  G.coercive.continuousLinearEquivOfBilin

theorem represents (x : E) : G.D x = G.equiv x := by
  let _ := reg.complete
  exact G.coercive.unique_continuousLinearEquivOfBilin (fun _ => rfl)

def inverse := G.equiv.symm.toContinuousLinearMap

theorem solve (x : E) : G.D (G.inverse x) = x := by
  rw [G.represents]
  exact G.equiv.apply_symm_apply x

/-- Measuring squared momentum in units of half the gap leaves a
uniform contraction for every dimensionless parameter up to one. -/
def step : E →L[ℝ] E := (G.d/2) • G.inverse

theorem contraction (x : E) : ‖G.step x‖ ≤ 1/2 * ‖x‖ := by
  have he := G.estimate (G.inverse x)
  rw [G.solve] at he
  rw [step,smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (half_pos G.positive)]
  linarith

end Gap
end
end FromAxioms.FiniteGap
