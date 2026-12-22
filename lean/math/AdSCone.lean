import math.AdSConeOrder

/-!
# A two-sided domain of dependence for enclosed mass

In boundary time no outgoing or incoming speed exceeds one. The
comparison between two slices uses the boundary-clock difference
and only balls strictly inside the compact radial interval.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set

def boundaryTime (s : Evolution) (t : ℝ) := ∫ z in (0:ℝ)..t, s.speed (z,π/2)

variable {s : Evolution} {T t x a b : ℝ}

@[simp] theorem time_zero (s : Evolution) : boundaryTime s 0 = 0 := by simp [boundaryTime]

theorem clock_rate (s : Evolution) (t : ℝ) :
    HasDerivAt (boundaryTime s) (s.speed (t,π/2)) t := by
  have c : Continuous (fun z => s.speed (z,π/2)) :=
    (smooth_speed s).continuous.comp (continuous_id.prodMk continuous_const)
  exact intervalIntegral.integral_hasDerivAt_right (c.intervalIntegrable _ _)
    (c.stronglyMeasurableAtFilter _ _) c.continuousAt

variable (h : s.solves T)
include h

theorem clock_mono : MonotoneOn (boundaryTime s) (Icc 0 T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => s.speed (z,π/2))
    (convex_Icc _ _) (fun _ _ => (clock_rate s _).continuousAt.continuousWithinAt)
    (fun _ _ => (clock_rate s _).hasDerivWithinAt) ?_
  rw [interior_Icc]
  exact fun _ u => (speed_pos h (Ioo_subset_Icc_self u)
    (right_mem_Icc.mpr (by positivity))).le

theorem clock_ge (u : t ∈ Icc (0:ℝ) T) : t ≤ boundaryTime s t := by
  have v : MonotoneOn (fun z => boundaryTime s z-z) (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => s.speed (z,π/2)-1)
      (convex_Icc _ _) (fun z _ => ((clock_rate s z).sub (hasDerivAt_id' z)).continuousAt.continuousWithinAt)
      (fun z _ => ((clock_rate s z).sub (hasDerivAt_id' z)).hasDerivWithinAt) ?_
    rw [interior_Icc]
    intro z e
    have p : π/4 ∈ interiorRadius := ⟨by positivity,by linarith [pi_pos]⟩
    have q := Ioo_subset_Icc_self e
    exact sub_nonneg.mpr ((speed_ge h q p).trans (fastest h q p))
  simpa using v (left_mem_Icc.mpr (u.1.trans u.2)) u u.1

variable (l : 0 ≤ a) (e : a ≤ b) (m : b ≤ T) (p : x ∈ interiorRadius)
  (w : x + (boundaryTime s b - boundaryTime s a) < π/2)
include l e m p w

theorem cone_in : mass s b x ≤ mass s a (x + (boundaryTime s b-boundaryTime s a)) := by
  let r := fun z => x + (boundaryTime s b - boundaryTime s z)
  have z : Icc a b ⊆ Icc 0 T := Icc_subset_Icc l m
  have q (u : ℝ) (y : u ∈ Icc a b) : r u ∈ interiorRadius := by
    have c := clock_mono h (z (left_mem_Icc.mpr e)) (z y) y.1
    have d := clock_mono h (z y) (z (right_mem_Icc.mpr e)) y.2
    exact ⟨add_pos_of_pos_of_nonneg p.1 (sub_nonneg.mpr d),
      lt_of_le_of_lt (add_le_add_right (sub_le_sub_left c _) _) w⟩
  have d (u : ℝ) (_ : u ∈ Icc a b) : HasDerivAt r (-s.speed (u,π/2)) u :=
    ((clock_rate s u).const_sub _).const_add _
  have v := inward_order h l m q d
    (fun u y => neg_le_neg (fastest h (z (Ioo_subset_Icc_self y)) (q u (Ioo_subset_Icc_self y))))
  simpa [r] using v (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e

theorem cone_out : mass s a x ≤ mass s b (x + (boundaryTime s b-boundaryTime s a)) := by
  let r := fun z => x + (boundaryTime s z - boundaryTime s a)
  have z : Icc a b ⊆ Icc 0 T := Icc_subset_Icc l m
  have q (u : ℝ) (y : u ∈ Icc a b) : r u ∈ interiorRadius := by
    have c := clock_mono h (z (left_mem_Icc.mpr e)) (z y) y.1
    have d := clock_mono h (z y) (z (right_mem_Icc.mpr e)) y.2
    exact ⟨add_pos_of_pos_of_nonneg p.1 (sub_nonneg.mpr c),
      lt_of_le_of_lt (add_le_add_right (sub_le_sub_right d _) _) w⟩
  have d (u : ℝ) (_ : u ∈ Icc a b) : HasDerivAt r (s.speed (u,π/2)) u :=
    ((clock_rate s u).sub_const _).const_add _
  have v := outward_order h l m q d
    (fun u y => fastest h (z (Ioo_subset_Icc_self y)) (q u (Ioo_subset_Icc_self y)))
  simpa [r] using v (left_mem_Icc.mpr e) (right_mem_Icc.mpr e) e

end
end Theory.AdSConcentration
