import FromAxioms.NullEnergyDomain
import FromAxioms.NullRightAlgebra

/-!
# The right charge and entropy are intrinsic to the right state

Changing the purification on the opposite side leaves the charge
unchanged. The same is true of finiteness of the relative entropy
and of the vacuum-subtracted entropy on its domain.
-/
namespace FromAxioms.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open RelativeGraph

variable {C : Cut} {x y : Space C} {m t b A : ℝ} {z : ℂ} {B : Region}

theorem part_restrict {R : Set ℂ}
    (h : Same ((B.split C m).left t).commutant x y) (ℏ : ℝ)
    (k : ∀ᵐ w ∂volume.restrict R, ∀ᶠ n in atTop, ∀ p ∈ window w n,
      (B.moveBy C t).height p = C.height p + b) :
    part x ℏ m B t R b = part y ℏ m B t R b := by
  unfold part
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  apply integral_congr_ae
  filter_upwards [k] with w hw
  exact same_generator h ℏ w hw hu

/-- The right charge only uses the right restriction, without requiring
a common choice of purifying vector or any relation on the left. -/
theorem right_restrict
    (h : Same (((Disk.region z A).split C m).left t).commutant x y) (ℏ : ℝ) :
    right x ℏ m z A t = right y ℏ m z A t := by
  unfold right
  refine congrArg₂ (· + ·) (part_restrict h ℏ ?_) (part_restrict h ℏ ?_)
  · filter_upwards [ae_restrict_mem (show MeasurableSet (Disk.disk z A)ᶜ from
      measurableSet_closedBall.compl)] with w hw
    exact outside C z A hw t
  exact (ae_interior z A).mono fun _ hw => inside C z A hw t

theorem relative_restrict {v w : State C.space}
    (h : Same ((B.split C m).left t).commutant v.val w.val)
    (i : Integrable (fun r => r) ((B.split C m).law v t)) :
    Integrable (fun r => r) ((B.split C m).law w t) ∧
      (B.split C m).entropy v t = (B.split C m).entropy w t := by
  let q := B.split C m
  have a := (q.logarithm v t).1.mpr i
  have cyc := NullPatch.cyclic (vacuum m) (vacuum m) q.product
  have d : density (q.left t).toStarSubalgebra q.Ω v.val =
      density (q.left t).toStarSubalgebra q.Ω w.val :=
    funext (h.density_eq (cyc t))
  have b : FiniteAt (q.left t) q.Ω w.val := by
    unfold FiniteAt
    rw [← d]
    exact a
  refine ⟨(q.logarithm w t).1.mp b,?_⟩
  change q.entropy v t = q.entropy w t
  rw [← (q.logarithm v t).2 a,← (q.logarithm w t).2 b]
  exact RelativeGraph.entropy_congr (N:=q.left)
    (NullPatch.growing (vacuum m) (vacuum m) q.product) q.Ω
    (NullPatch.norm_vacuum (vacuum m) (vacuum m) q.product) cyc h le_rfl

theorem entropy_restrict {v w : State C.space}
    (h : Same (((Disk.region z A).split C m).left t).commutant v.val w.val)
    (i : Integrable (fun r => r) (((Disk.region z A).split C m).law v t)) (ℏ : ℝ) :
    entropy v ℏ m z A t = entropy w ℏ m z A t := by
  rw [entropy,entropy,right_restrict h,(relative_restrict h i).2]

end
end FromAxioms.NullStress
