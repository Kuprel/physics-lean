import math.EuclideanWordData
import math.DenseEffect

/-!
# Removing imaginary time from separated probe data
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open WightmanDomain
open scoped InnerProductSpace ComplexConjugate

namespace Admissible
variable {X : Type*} {s : Table X} (h : Admissible s)

def embed (a : Symbol X) : Packet X →ₗ[ℂ] h.H :=
  h.includePacket.comp (prepare a)

theorem valid (a : Symbol X) (d : DenseRange (h.embed a)) :
    DenseEffect.Valid (h.embed a) (entry s a) where
  dense := d
  add p q r := by simp only [entry,map_add]
  scale p c q := by simp only [entry,map_smul,smul_eq_mul]
  hermitian p q := by
    rw [← h.inner_entry,← h.inner_entry,inner_conj_symm]
    exact WightmanDomain.symmetric h.space a q p
  bound p q := by
    change _ ≤ ‖h.includePacket _‖ * ‖h.includePacket _‖
    rw [h.norm,h.norm]
    exact h.bound a p q
  nonneg := h.nonneg a

theorem heatValid : DenseEffect.Valid h.includePacket (entry s none) :=
  h.valid none h.space.dense

def step : h.H →L[ℂ] h.H := h.heatValid.effect

theorem step_pos : h.step.IsPositive := h.heatValid.positive
theorem symmetry (x y : h.H) : ⟪h.step x,y⟫_ℂ = ⟪x,h.step y⟫_ℂ :=
  h.step_pos.isSymmetric x y

theorem step_bound : ‖h.step‖ ≤ 1 := h.heatValid.contraction

theorem step_apply (p : Packet X) :
    h.step (h.includePacket p) = h.includePacket (prepend none p) :=
  DenseEffect.ext_vector h.space.dense fun q =>
    (h.heatValid.pairing q p).trans (h.inner_entry none q p).symm

theorem fixed : h.step h.vacuumVector = h.vacuumVector :=
  (h.step_apply _).trans h.prepend_vacuum

theorem unsmear_bound (i : X) (p : Packet X) (x : h.H) :
    ‖⟪h.includePacket (prepend (some i) p),x⟫_ℂ‖ ≤
      ‖h.step (h.includePacket p)‖ * ‖h.step x‖ := by
  refine h.space.dense.induction_on x
    (isClosed_le (continuous_const.inner continuous_id).norm
      (continuous_const.mul h.step.continuous.norm)) fun q => ?_
  change ‖⟪_,h.includePacket q⟫_ℂ‖ ≤ _ * ‖h.step (h.includePacket q)‖
  rw [WightmanDomain.symmetric,h.inner_entry,h.step_apply,h.step_apply,h.norm,h.norm]
  exact h.bound (some i) p q

/-- A component killed by the time step is orthogonal to the vacuum
and to every word, even to words starting with a probe. -/
theorem step_zero {x : h.H} (hx : h.step x = 0) : x = 0 := by
  have o (p : Packet X) : ⟪h.includePacket (prepend none p),x⟫_ℂ = 0 := by
    rw [← h.step_apply,h.symmetry,hx,inner_zero_right]
  apply word_ext h.space
  intro w
  rw [inner_zero_right]
  cases w with
  | nil =>
    change ⟪h.vacuumVector,x⟫_ℂ = 0
    rw [← h.prepend_vacuum]
    exact o _
  | cons a w =>
    rw [← prepend_ket]
    cases a with
    | none => exact o _
    | some i =>
      have b := h.unsmear_bound i (ket w) x
      rw [hx,norm_zero,mul_zero] at b
      exact norm_le_zero_iff.mp b

theorem injective : Function.Injective h.step := by
  intro x y e
  apply sub_eq_zero.mp
  apply h.step_zero
  rw [map_sub,e,sub_self]

theorem step_dense : DenseRange h.step := by
  have t : CyclicIsometry.Total h.step := by
    intro x e
    apply h.step_zero
    apply inner_self_eq_zero (𝕜 := ℂ) |>.mp
    rw [← h.symmetry]
    exact e _
  change Dense (LinearMap.range h.step.toLinearMap : Set h.H)
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  exact CyclicIsometry.full t (Submodule.isClosed_topologicalClosure _)
    (fun x => Submodule.le_topologicalClosure _ (LinearMap.mem_range_self _ x))

theorem smoothedDense (i : X) : DenseRange (h.embed (some i)) := by
  have d := h.step_dense.comp h.space.dense h.step.continuous
  rw [show h.step ∘ h.space.j = h.embed (some i) from funext h.step_apply] at d
  exact d

def observable (i : X) : h.H →L[ℂ] h.H :=
  (h.valid (some i) (h.smoothedDense i)).effect

theorem observable_pos (i : X) : (h.observable i).IsPositive :=
  (h.valid (some i) (h.smoothedDense i)).positive

theorem contraction (i : X) : ‖h.observable i‖ ≤ 1 :=
  (h.valid (some i) (h.smoothedDense i)).contraction

theorem pairing (i : X) (p q : Packet X) :
    ⟪h.step (h.includePacket p),h.observable i (h.step (h.includePacket q))⟫_ℂ =
      entry s (some i) p q := by
  rw [h.step_apply,h.step_apply]
  exact (h.valid (some i) (h.smoothedDense i)).pairing p q

theorem insert (i : X) (p : Packet X) :
    h.step (h.observable i (h.step (h.includePacket p))) =
      h.includePacket (prepend (some i) p) := by
  apply DenseEffect.ext_vector h.space.dense
  intro q
  rw [← h.symmetry]
  exact (h.pairing i q p).trans (h.inner_entry _ _ _).symm

end Admissible

end
end Theory.EuclideanWord
