import math.EventFeedbackSource

/-!
# A positive expanding branch in the clock of the light mode

The normalized scale starts at one. The explicit solution is
polynomial in the phase of the light clock divided by its gap
at launch. It works for every pair of positive populations.
-/
namespace Theory.EventGeometry.Feedback
noncomputable section
open Real Set Filter Topology

structure World where
  F : Fluid
  κ : ℝ
  gravity : 0 < κ

namespace World
variable (W : World) {x : ℝ}

def h := √(W.κ*(W.F.A+W.F.B)/3)
def v (x : ℝ) := W.h + W.κ*W.F.A*x/6
def size (x : ℝ) := 1 + W.h*x + W.κ*W.F.A*x^2/12
def proper (x : ℝ) := x + W.h*x^2/2 + W.κ*W.F.A*x^3/36

theorem h_pos : 0 < W.h := by
  have d := W.F.dust
  have r := W.F.radiation
  have k := W.gravity
  unfold h
  positivity

theorem h_sq : W.h^2 = W.κ*(W.F.A+W.F.B)/3 :=
  sq_sqrt (by
    have d := W.F.dust
    have r := W.F.radiation
    have k := W.gravity
    positivity)

theorem fast (p : 0 ≤ x) : 0 < W.v x := by
  have a := W.h_pos
  have d := W.F.dust
  have k := W.gravity
  unfold v
  positivity

theorem expands (p : 0 ≤ x) : 1 ≤ W.size x := by
  have a := W.h_pos
  have d := W.F.dust
  have k := W.gravity
  unfold size
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem large (p : 0 ≤ x) : 0 < W.size x := one_pos.trans_le (W.expands p)

theorem longer (p : 0 < x) : x < W.proper x := by
  have a := W.h_pos
  have d := W.F.dust
  have k := W.gravity
  unfold proper
  exact (lt_add_of_pos_right _ (by positivity)).trans (lt_add_of_pos_right _ (by positivity))

theorem origin : W.size 0 = 1 ∧ W.proper 0 = 0 ∧ W.v 0 = W.h := by
  simp [size,proper,v]

theorem constraint (x : ℝ) : 3*(W.v x)^2 = W.κ*(W.F.A*W.size x + W.F.B) := by
  unfold v size
  linear_combination 3 * W.h_sq

theorem dproper (x : ℝ) : HasDerivAt W.proper (W.size x) x := by
  have d := hasDerivAt_id' x
  apply ((d.add (((d.pow 2).const_mul W.h).div_const 2)).add
    (((d.pow 3).const_mul (W.κ*W.F.A)).div_const 36)).congr_deriv
  norm_num [size]
  ring

theorem dsize (x : ℝ) : HasDerivAt W.size (W.v x) x := by
  have d := hasDerivAt_id' x
  apply (((d.const_mul W.h).const_add 1).add
    (((d.pow 2).const_mul (W.κ*W.F.A)).div_const 12)).congr_deriv
  norm_num [v]
  ring

theorem dv (x : ℝ) : HasDerivAt W.v (W.κ*W.F.A/6) x := by
  apply ((((hasDerivAt_id' x).const_mul (W.κ*W.F.A)).div_const 6).const_add W.h).congr_deriv
  ring

theorem growing : StrictMonoOn W.size (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (W.dsize x).continuousAt.continuousWithinAt)
  intro x p
  rw [(W.dsize x).deriv]
  exact W.fast (interior_subset p : x ∈ Ici 0)

theorem ticking : StrictMonoOn W.proper (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
    (fun x _ => (W.dproper x).continuousAt.continuousWithinAt)
  intro x p
  rw [(W.dproper x).deriv]
  exact W.large (interior_subset p : x ∈ Ici 0)

end World

end
end Theory.EventGeometry.Feedback
