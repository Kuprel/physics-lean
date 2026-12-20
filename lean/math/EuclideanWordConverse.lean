import math.EuclideanWordTime
import math.HeatBoundary

/-!
# Recovering the transfer step from real time
-/
namespace Theory.EuclideanWord
noncomputable section
set_option autoImplicit false

open HeatGenerator HamiltonianDictionary Set
open scoped InnerProductSpace

namespace Sample
variable {X : Type*} {E K : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {M : Sample X E} {N : Sample X K}
    (m : M.Cyclic) (n : N.Cyclic)

/-- The squared distance between the transported heat trajectories
starts at zero and cannot grow, by positivity of the second generator. -/
theorem heat_compare (L : E →L[ℂ] K)
    (e : ∀ x y, (x,y) ∈ (energy m).graph → (L x,L y) ∈ (energy n).graph)
    (v : (energy m).domain) {u : ℝ} (hu : 0 ≤ u) :
    L ((heat m).T u v.val) = (heat n).T u (L v.val) := by
  let _ := InnerProductSpace.rclikeToReal ℂ K
  obtain ⟨w,hw,_⟩ := (energy n).mem_graph_iff.mp (e _ _ ((energy m).mem_graph v))
  change w.val = L v.val at hw
  let f := fun s => L ((heat m).T s v.val) - (heat n).T s w.val
  let g := fun s => L ((heat m).T s (energy m v)) - (heat n).T s (energy n w)
  have pos (t : ℝ) (ht : 0 < t) : 0 ≤ (⟪g t,f t⟫_ℂ).re := by
    apply nonnegative n
    exact (energy n).graph.sub_mem (e _ _ (HeatBoundary.graph (heat m) v ht))
      (HeatBoundary.graph (heat n) w ht)
  have d (t : ℝ) (ht : t ∈ interior (Ici (0:ℝ))) :
      HasDerivAt f (-(g t)) t := by
    rw [interior_Ici] at ht
    have a := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (HeatBoundary.diff (heat m) v ht)
    have b := a.sub (HeatBoundary.diff (heat n) w ht)
    change HasDerivAt f (L (-((heat m).T t (energy m v))) -
      -((heat n).T t (energy n w))) t at b
    rw [map_neg,neg_sub_neg] at b
    unfold g
    rw [neg_sub]
    exact b
  have c : Continuous f :=
    (L.continuous.comp ((heat m).strong v.val)).sub ((heat n).strong w.val)
  have a : AntitoneOn (fun t => ‖f t‖^2) (Ici (0:ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (c.norm.pow 2).continuousOn
      (fun t ht => (d t ht).norm_sq.differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [(d t ht).norm_sq.deriv,real_inner_comm,real_inner_eq_re_inner ℂ,
      RCLike.re_to_complex,inner_neg_left,Complex.neg_re]
    rw [interior_Ici] at ht
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (neg_nonpos.mpr (pos t ht))
  have le := a (le_refl (0:ℝ)) hu hu
  have z : f 0 = 0 := by simp only [f,(heat m).zero,(heat n).zero,hw,sub_self]
  change ‖f u‖^2 ≤ ‖f 0‖^2 at le
  rw [z,norm_zero,zero_pow (by decide : 2 ≠ 0)] at le
  have zero := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _)))
  change L ((heat m).T u v.val) - (heat n).T u w.val = 0 at zero
  rw [hw] at zero
  exact sub_eq_zero.mp zero

theorem lower_time {U : E ≃ₗᵢ[ℂ] K} (e : ∀ t x, U ((time m).U t x) = (time n).U t (U x)) :
    ∀ x, U (M.T x) = N.T (U x) := by
  have a := HamiltonianDictionary.transport e
  rw [generates,generates] at a
  have d : DenseRange (fun v : (energy m).domain => v.val) :=
    denseRange_subtype_val.mpr (HeatGenerator.dense _)
  refine congrFun (d.equalizer (U.continuous.comp M.T.continuous)
    (N.T.continuous.comp U.continuous) (funext fun v => ?_))
  have k := heat_compare m n U.toLinearIsometry.toContinuousLinearMap
    (fun x y => (a x y).mp) v zero_le_one
  change U (M.fractional 1 v.val) = N.fractional 1 (U v.val) at k
  rw [M.unit_step,N.unit_step] at k
  exact k

theorem time_iff {U : E ≃ₗᵢ[ℂ] K} :
    (∀ x, U (M.T x) = N.T (U x)) ↔
    ∀ t x, U ((time m).U t x) = (time n).U t (U x) :=
  ⟨lift_time m n,lower_time m n⟩

end Sample

end
end Theory.EuclideanWord
