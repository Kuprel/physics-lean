import Mathlib

/-!
# The quadratic kinetic symbol from one family of frame comparisons

Take a homogeneous second-order symbol, with arbitrary mixed terms and
a possibly anisotropic spatial part. Time normalization fixes its value
at rest. Compare rest with speed 4/5 in each spatial direction. A pair
of opposite comparisons separates the mixed and spatial coefficients.
The argument allows operator-valued coefficients.
-/
namespace FromAxioms.KineticFrame
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup E] [Module ℝ E]

structure Form (X E : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [AddCommGroup E] [Module ℝ E] where
  time : E
  mix : X →ₗ[ℝ] E
  space : X →ₗ[ℝ] X →ₗ[ℝ] E

variable (K : Form X E)

def symbol (t : ℝ) (p : X) := t^2 • K.time + t • K.mix p + K.space p p

def agrees := ∀ p : X, symbol K (5*‖p‖) ((4:ℝ) • p) = symbol K (3*‖p‖) 0

theorem split (h : agrees K) (p : X) :
    K.mix p = 0 ∧ K.space p p = -(‖p‖^2 • K.time) := by
  have hp := h p
  have hn := h (-p)
  simp only [symbol,map_smul,LinearMap.smul_apply,map_zero,smul_zero,
    add_zero,map_neg,LinearMap.neg_apply,norm_neg] at hp hn
  constructor
  · by_cases hz : p = 0
    · rw [hz,map_zero]
    have he : (40 * ‖p‖) • K.mix p = 0 := by
      linear_combination (norm := module) hp - hn
    exact (smul_eq_zero.mp he).resolve_left (by positivity)
  · linear_combination (norm := module) (1/32:ℝ) • hp + (1/32:ℝ) • hn

theorem forced (h : agrees K) (t : ℝ) (p : X) :
    symbol K t p = (t^2 - ‖p‖^2) • K.time := by
  obtain ⟨hm,hp⟩ := split K h p
  rw [symbol,hm,smul_zero,add_zero,hp,sub_smul,sub_eq_add_neg]

theorem iff_standard : agrees K ↔
    ∀ t p, symbol K t p = (t^2 - ‖p‖^2) • K.time := by
  refine ⟨forced K,fun h p => ?_⟩
  rw [h,h,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4),norm_zero]
  congr 1
  ring

section Construction
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
def canonical (v : E) : Form Y E where
  time := v
  mix := 0
  space :=
    { toFun := fun p => (innerₗ Y p).smulRight (-v)
      map_add' := by intro p q; ext x; simp [add_smul,add_comm]
      map_smul' := by intro r p; ext x; simp [smul_smul] }

theorem compatible (v : E) : agrees (canonical (Y := Y) v) := by
  apply (iff_standard _).mpr
  intro t p
  simp [canonical,symbol,sub_eq_add_neg,add_smul]

end Construction
end
end FromAxioms.KineticFrame
