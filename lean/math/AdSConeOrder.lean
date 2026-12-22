import math.AdSCausalFlux

/-!
# Order of the mass along comparison curves

Every inward curve moving at least as fast as the local light speed
gives an upper bound on the mass that can reach its endpoint. The
outward comparison gives the reverse bound.
-/
namespace Theory.AdSConcentration
noncomputable section
set_option autoImplicit false
open UnsolvedTargets.AdSDynamics Real Set

variable {s : Evolution} {T t x a b : ℝ} {r v : ℝ → ℝ}

theorem path_cont (s : Evolution) (c : ContinuousOn r (Icc a b))
    (p : ∀ z ∈ Icc a b, r z ∈ interiorRadius) :
    ContinuousOn (fun z => mass s z (r z)) (Icc a b) := by
  have f : ContinuousOn (fun z => factor (r z)) (Icc a b) :=
    fun z e => (factor_deriv (p z e)).continuousAt.comp_continuousWithinAt (c z e)
  exact f.mul (continuousOn_const.sub ((smooth_A s).continuous.comp_continuousOn
    (continuousOn_id.prodMk c)))

variable (h : s.solves T)
include h

theorem speed_order (u : t ∈ Icc (0:ℝ) T) :
    MonotoneOn (fun y => s.speed (t,y)) (Icc (0:ℝ) (π/2)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun y => drift y*(1-s.A (t,y))*exp (-s.δ (t,y))) (convex_Icc _ _)
    (fun _ _ => (space_deriv (smooth_speed s) t _).continuousAt.continuousWithinAt) ?_ ?_
  · rw [interior_Icc]
    exact fun _ p => (speed_deriv h u p).hasDerivWithinAt
  rw [interior_Icc]
  intro y p
  exact mul_nonneg (mul_nonneg (coeff p).2.1.le (sub_nonneg.mpr (A_le h u p))) (exp_pos _).le

theorem fastest (u : t ∈ Icc (0:ℝ) T) (p : x ∈ interiorRadius) :
    s.speed (t,x) ≤ s.speed (t,π/2) :=
  speed_order h u (Ioo_subset_Icc_self p) (right_mem_Icc.mpr (p.1.trans p.2).le) p.2.le

variable (l : 0 ≤ a) (m : b ≤ T)
  (p : ∀ z ∈ Icc a b, r z ∈ interiorRadius) (d : ∀ z ∈ Icc a b, HasDerivAt r (v z) z)
include l m p d

theorem inward_order (c : ∀ z ∈ Ioo a b, v z ≤ -s.speed (z,r z)) :
    AntitoneOn (fun z => mass s z (r z)) (Icc a b) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun z => current s z (r z)+v z*density s z (r z)) (convex_Icc _ _)
    (path_cont s (fun z e => (d z e).continuousAt.continuousWithinAt) p) ?_ ?_
  · rw [interior_Icc]
    intro z e
    exact (moving_mass h ⟨l.trans_lt e.1,e.2.trans_le m⟩ (p z (Ioo_subset_Icc_self e))
      (d z (Ioo_subset_Icc_self e))).hasDerivWithinAt
  rw [interior_Icc]
  intro z e
  have u : z ∈ Icc (0:ℝ) T := ⟨l.trans e.1.le,e.2.le.trans m⟩
  have w := p z (Ioo_subset_Icc_self e)
  have j := (abs_le.mp (dominant h u w)).2
  linarith only [j,mul_le_mul_of_nonneg_right (c z e) (density_nonneg h u w)]

theorem outward_order (c : ∀ z ∈ Ioo a b, s.speed (z,r z) ≤ v z) :
    MonotoneOn (fun z => mass s z (r z)) (Icc a b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun z => current s z (r z)+v z*density s z (r z)) (convex_Icc _ _)
    (path_cont s (fun z e => (d z e).continuousAt.continuousWithinAt) p) ?_ ?_
  · rw [interior_Icc]
    intro z e
    exact (moving_mass h ⟨l.trans_lt e.1,e.2.trans_le m⟩ (p z (Ioo_subset_Icc_self e))
      (d z (Ioo_subset_Icc_self e))).hasDerivWithinAt
  rw [interior_Icc]
  intro z e
  have u : z ∈ Icc (0:ℝ) T := ⟨l.trans e.1.le,e.2.le.trans m⟩
  have w := p z (Ioo_subset_Icc_self e)
  have j := (abs_le.mp (dominant h u w)).1
  linarith only [j,mul_le_mul_of_nonneg_right (c z e) (density_nonneg h u w)]

end
end Theory.AdSConcentration
