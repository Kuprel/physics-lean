import math.SharpBoost
import physics.SharpWard

/-!
# Analytic Ward identity in the ordered tube

The spatial sections and the complex time variables are independent.
Translate the representatives of the sections to the desired Euclidean
times, then use one-variable analytic uniqueness. The sign of the
spatial term follows from the factor of minus i in the time variable.
-/
namespace Theory.SharpBoost
open Function Finset Complex
open BulkDistribution (Test)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open PlaneWard (X)
open SliceSmooth (space)
open SliceMaps (restrict)
open SharpAnalytic (M D tube)
open FiniteTube (axis)
open TimeGaps (Points)
open SectionDecay (Profiles Tests Times q)
open SchwartzMoves (move)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t}

variable (A : Model ht)

def term (i : Fin k) (F : Tests k) (r : Times k) (z : Points k) :=
  D A i z (q r (update F i (X (F i)))) -
    z i * M A z (q r (update F i (space (F i))))

theorem rotate (s r : Times k) (F : Tests k) (i : Fin k) :
    SharpWard.value A i (adjusted s r F) s = I * term A i F r (axis s) := by
  have e : restrict (s i) (X (adjusted s r F i)) = restrict (r i) (X (F i)) :=
    restrict_eq _ _ _ _ fun x => by rw [PlaneWard.X_read,PlaneWard.X_read,adjusted,atTime_read]
  have d : restrict (s i) (space (adjusted s r F i)) = restrict (r i) (space (F i)) :=
    restrict_eq _ _ _ _ (atTime_space _ _ _)
  rw [SharpWard.value,SharpRotation.K,q_adjusted,e,d,term,update_q,update_q]
  have m : I * axis s i = s i := by
    rw [axis,mul_left_comm,I_mul_I,neg_mul_neg,mul_one]
  rw [mul_sub,← mul_assoc,m]

def total (F : Tests k) (r : Times k) (z : Points k) := ∑ i, term A i F r z

theorem analytic (F : Tests k) (r : Times k) : SharpLine.Along (total A F r) := by
  intro Z a w p
  simp only [Function.comp_def,total,term]
  refine DifferentiableAt.fun_sum fun i _ => ?_
  exact (SharpAnalytic.line_D A i _ a p).sub (((differentiable_pi.mp a i) w).mul
    ((SharpAnalytic.diff A p _).comp _ (a w)))

theorem on_axis (h : 2*t ≤ UniformClustering.radius) (F : Tests k) (r : Times k)
    (s : Times k) (p : axis s ∈ tube k) : total A F r (axis s) = 0 := by
  have b := SharpWard.zero A h p (adjusted s r F)
  simp only [rotate,← mul_sum] at b
  exact (mul_eq_zero.mp b).resolve_left I_ne_zero

theorem identity (h : 2*t ≤ UniformClustering.radius) (F : Tests k) (r : Times k)
    {z : Points k} (p : z ∈ tube k) : ∑ i, term A i F r z = 0 :=
  SharpLine.vertical (analytic A F r) (SharpLine.const 0) (on_axis A h F r) p

end
end Theory.SharpBoost
