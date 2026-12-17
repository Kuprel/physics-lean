import FromAxioms.NullWaveBounds

/-!
# Bounds for every vector on the coherent core

The probe limits make the continuous profiles independent of
the chosen finite decomposition of a one-particle vector.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule
open scoped ContDiff FourierTransform SchwartzMap

namespace Core

theorem profile_add (v w : Core) (ℏ : ℝ) :
    (v.plus w).profile ℏ = fun z u => v.profile ℏ z u + w.profile ℏ z u :=
  funext fun _ => funext fun _ => Mode.potential_add _ _ _ _

theorem current_add (v w : Core) (ℏ : ℝ) :
    (v.plus w).current ℏ = fun z u => v.current ℏ z u + w.current ℏ z u :=
  funext fun _ => funext fun _ => Mode.current_add _ _ _ _

theorem profile_scale (v : Core) (c : ℂ) (ℏ : ℝ) :
    (scale c v).profile ℏ = fun z u => c * v.profile ℏ z u :=
  funext fun _ => funext fun _ => Mode.potential_times _ _ _ _

theorem current_scale (v : Core) (c : ℂ) (ℏ : ℝ) :
    (scale c v).current ℏ = fun z u => c * v.current ℏ z u :=
  funext fun _ => funext fun _ => Mode.current_times _ _ _ _

theorem finite_bounds (ℏ : ℝ) {x : One} (h : x ∈ packets) :
    ∃ v : Core, v.vector = x ∧ Bounds (v.profile ℏ) (v.current ℏ) := by
  unfold packets at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨v,g⟩,rfl⟩ := hx
    exact ⟨simple v g,rfl,simple_bounds _ _ _⟩
  | zero =>
    obtain ⟨v,_⟩ := Mode.visible 0
    refine ⟨scale 0 (simple v 0),by simp [scale],?_⟩
    rw [profile_scale,current_scale]
    exact (simple_bounds _ _ _).scale _
  | add _ _ _ _ i j =>
    obtain ⟨v,rfl,hv⟩ := i
    obtain ⟨w,rfl,hw⟩ := j
    refine ⟨plus v w,rfl,?_⟩
    rw [profile_add,current_add]
    exact hv.add hw
  | smul c _ _ i =>
    obtain ⟨v,rfl,hv⟩ := i
    refine ⟨scale c v,rfl,?_⟩
    rw [profile_scale,current_scale]
    exact hv.scale _

theorem controlled (v : Core) (ℏ : ℝ) : Bounds (v.profile ℏ) (v.current ℏ) := by
  obtain ⟨w,e,h⟩ := finite_bounds ℏ v.finite
  have p : v.profile ℏ = w.profile ℏ := by
    funext z u
    have d := w.sharp ℏ z u 0
    rw [e] at d
    exact tendsto_nhds_unique (v.sharp ℏ z u 0) d
  have q : v.current ℏ = w.current ℏ := by
    funext z u
    have d : HasDerivAt (v.profile ℏ z) (v.current ℏ z u) u :=
      (v.line _).potential_deriv ℏ u
    rw [p] at d
    exact d.unique ((w.line _).potential_deriv ℏ u)
  rwa [p,q]

variable (v : Core) (ℏ : ℝ)

theorem solution_cont : Continuous (fun p : ℂ × ℝ => v.solution ℏ p.1 p.2) :=
  continuous_const.mul (continuous_re.comp (v.controlled ℏ).first)

theorem derivative_cont : Continuous (fun p : ℂ × ℝ => v.derivative ℏ p.1 p.2) :=
  continuous_const.mul (continuous_re.comp (v.controlled ℏ).second)

theorem bounds :
    ∃ A : ℂ → ℝ, ∃ B : ℝ → ℝ, MemLp A 2 volume ∧ Integrable B ∧
    Integrable (fun u => ‖u‖ * B u) ∧ (∀ z, 0 ≤ A z) ∧ (∀ u, 0 ≤ B u) ∧
    (∀ z u, ‖v.solution ℏ z u‖ ≤ A z) ∧ (∀ z u, ‖v.derivative ℏ z u‖ ≤ A z) ∧
    (∀ z u, ‖v.derivative ℏ z u‖ ≤ A z * B u) := by
  obtain ⟨A,B,i,j,k,a,b,f,g,d⟩ := (v.controlled ℏ).bound
  refine ⟨fun z => 2*A z,B,i.const_mul 2,j,k,fun z => mul_nonneg two_pos.le (a z),b,?_,?_,?_⟩
  · intro z u
    rw [solution,norm_mul,Real.norm_of_nonneg two_pos.le,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (f z u)) two_pos.le
  · intro z u
    rw [derivative,norm_mul,Real.norm_of_nonneg two_pos.le,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (g z u)) two_pos.le
  intro z u
  rw [derivative,norm_mul,Real.norm_of_nonneg two_pos.le,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((abs_re_le_norm _).trans (d z u)) two_pos.le

end Core

end
end FromAxioms.NullStress
