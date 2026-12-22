import math.TimePlane
import physics.SharpBoost

/-!
# Decay of the sharp scalar moment after insertion of tests

The derivative estimate is needed only at strictly positive depths.
A Cauchy circle independent of all real times suffices.
-/
namespace Theory.TimeSample
open Metric Function Complex
open TimeGaps (Points gaps)
open TimePlane (place)
open TimeDecay (Rapid)
open SectionDecay (Times Profiles Tests q tail)
open SharpAnalytic (M D tube change)
open ScalarHamiltonian (vacuum)
open ScalarTransfer (Model)
open SmearFourth (Weak)
open FiniteTube (axis)
noncomputable section
variable {k : ℕ} {t : ℝ} {ht : Weak t} (A : Model ht) {s : Times k}

def sample (s : Times k) (F : Tests k) (r : Times k) := M A (place r s) (q r F)
def slope (s : Times k) (i : Fin k) (F : Tests k) (r : Times k) := D A i (place r s) (q r F)

theorem vector_bound (F : Tests k) {L y : ℝ} (a : 0 ≤ L) (b : 0 < y) (c : y ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (r : Times k) (z : Points k),
      (∀ j, y ≤ -(gaps 0 z j).im) → 1+‖gaps 0 z‖ ≤ L*(1+‖r‖) →
      ‖SharpAnalytic.vec A z (q r F)‖ ≤ tail r * C := by
  obtain ⟨d,B,h,e⟩ := SliceMaps.bound (ι := Fin k) A k
  let R := B * L^d / y^d
  have p : 0 ≤ R := by unfold R; positivity
  refine ⟨R * SectionDecay.budget (d+(k+1)) F,
    mul_nonneg p (SectionDecay.budget_nonneg _ _),fun r z u l => ?_⟩
  have j : z ∈ tube k := fun i => neg_pos.mp (b.trans_le (u i))
  rw [SharpAnalytic.read A j]
  refine (e some _ y b c u (q r F)).trans ?_
  have m : (1+‖r‖)^d * ∏ i, ‖q r F i‖ ≤ tail r * SectionDecay.budget (d+(k+1)) F := by
    simpa only [sub_zero,norm_zero,add_zero,one_pow,one_mul] using SectionDecay.majorant d r 0 F
  calc
    _ ≤ B * (L*(1+‖r‖))^d / y^d * ∏ i, ‖q r F i‖ := by gcongr
    _ = R * ((1+‖r‖)^d * ∏ i, ‖q r F i‖) := by rw [mul_pow]; unfold R; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left m p).trans_eq (mul_left_comm _ _ _)

theorem projection_bound (x : ScalarHamiltonian.K A) (F : Tests k) {L y : ℝ}
    (a : 0 ≤ L) (b : 0 < y) (c : y ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (r : Times k) (z : Points k),
      (∀ j, y ≤ -(gaps 0 z j).im) → 1+‖gaps 0 z‖ ≤ L*(1+‖r‖) →
      ‖inner ℂ x (SharpAnalytic.vec A z (q r F))‖ ≤ tail r * C := by
  obtain ⟨C,p,e⟩ := vector_bound A F a b c
  refine ⟨‖x‖*C,by positivity,fun r z h m => ?_⟩
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (e r z h m)
    (norm_nonneg x)).trans_eq (mul_left_comm _ _ _))

theorem bound (F : Tests k) {L y : ℝ} (a : 0 ≤ L) (b : 0 < y) (c : y ≤ 1) :
    ∃ C, 0 ≤ C ∧ ∀ (r : Times k) (z : Points k),
      (∀ j, y ≤ -(gaps 0 z j).im) → 1+‖gaps 0 z‖ ≤ L*(1+‖r‖) →
      ‖M A z (q r F)‖ ≤ tail r * C :=
  projection_bound A (vacuum A) F a b c

theorem cont (p : axis s ∈ tube k) (F : Tests k) : Continuous (sample A s F) :=
  continuous_iff_continuousAt.mpr fun r =>
    (SharpAnalytic.joint A (TimePlane.horizontal p r) (q r F)).comp (x := r)
      (f := fun u => (place u s,q u F))
      (((TimePlane.place_cont.comp (continuous_id.prodMk continuous_const)).prodMk
        (SectionDecay.joint.comp (continuous_id.prodMk continuous_const))).continuousAt)

theorem decay (p : axis s ∈ tube k) (F : Tests k) : Rapid (sample A s F) := by
  obtain ⟨y,h,u,l⟩ := FiniteTube.depth (show gaps 0 (axis s) ∈ HeatWords.domain (Fin k) from p)
  obtain ⟨C,c,b⟩ := bound A F (L := 3+2*‖s‖) (by positivity) h u
  refine ⟨cont A p F,C,c,fun r => b r (place r s) (fun i => ?_) ?_⟩
  · have e := TimePlane.gap_im (z := place r s) (u := axis s) (fun j => by simp [axis]) i
    rw [e]
    exact (l i).le
  linarith only [TimePlane.norm_gaps (place r s),TimePlane.norm_place r s,
    norm_nonneg r,mul_nonneg (norm_nonneg s) (norm_nonneg r)]

theorem slope_decay (p : axis s ∈ tube k) (i : Fin k) (F : Tests k) :
    Rapid (slope A s i F) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun r =>
    (SharpAnalytic.joint_D A (TimePlane.horizontal p r) i (q r F)).comp (x := r)
      (f := fun u => (place u s,q u F))
      (((TimePlane.place_cont.comp (continuous_id.prodMk continuous_const)).prodMk
        (SectionDecay.joint.comp (continuous_id.prodMk continuous_const))).continuousAt)),?_⟩
  obtain ⟨a,y,h,u,j,v,m⟩ := TimePlane.neighborhood p i
  obtain ⟨C,c,b⟩ := bound A F (L := 3+2*‖s‖) (by positivity) j v
  refine ⟨C/a,by positivity,fun r => ?_⟩
  let f (w : ℂ) := M A (change (place r s) i w) (q r F)
  have g : Differentiable ℂ (change (place r s) i) :=
    (SharpAnalytic.change_diff i).comp ((differentiable_const _).prodMk differentiable_id)
  have d (w : ℂ) (hw : w ∈ closedBall (0:ℂ) a) : DifferentiableAt ℂ f w := by
    have e : change (place r s) i w ∈ tube k := fun l => neg_pos.mp (j.trans_le (m r w hw l))
    exact (SharpAnalytic.diff A e _).comp w (g w)
  rw [← mul_div_assoc]
  refine norm_deriv_le_of_forall_mem_sphere_norm_le (f := f) h
    ⟨fun w hw => (d _ (ball_subset_closedBall hw)).differentiableWithinAt,
      fun w hw => (d _ (closure_ball_subset_closedBall hw)).continuousAt.continuousWithinAt⟩
    (fun w hw => b r _ (m r w (sphere_subset_closedBall hw)) (TimePlane.norm_bound _ _ _ ?_))
  rw [mem_sphere,dist_zero_right] at hw
  exact hw.le.trans u

end
end Theory.TimeSample
