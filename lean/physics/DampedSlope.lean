import math.DampedSlope
import physics.DampedCoverage

/-!
# Strict bounds on the logarithmic slope of the reduced energy

The first two moments determine the slope and its derivative. The
continuum above the threshold makes both comparisons strict.
-/
namespace Theory.DampedRadial
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology Real WilsonHankel LaplaceTests

open RadialShell WilsonInvariant RadialEnergy
variable {A : Data} {μ ν : Measure ℝ} {F : ℝ → ℝ} {m t : ℝ} {B : Set ℝ}

theorem tails (d : Sixth A) (a : MassUV.Law (scalar A) μ)
    (r : Represents (reduced A) ν) : Tails ν := by
  intro c
  let x := max c A.rate + 1
  have b : x ∈ ν.support := by
    rw [full_support d a r]
    exact mem_Ici.mpr ((le_max_right c A.rate).trans (le_add_of_nonneg_right zero_le_one))
  rw [Measure.mem_support_iff_forall] at b
  exact b _ (Ioi_mem_nhds (lt_of_le_of_lt (le_max_left c A.rate) (lt_add_one _)))

theorem first_moment (r : Represents (reduced A) ν) (p : 0 < t) :
    average ν 1 t = estimate A t * reduced A t := by
  have h := A.pos _ p
  rw [← current_eq r p,reduced,current,estimate]
  field_simp

theorem second_moment (r : Represents (reduced A) ν) (p : 0 < t) :
    average ν 2 t = (A.localMass t^2 + 35/4/t^2) * reduced A t := by
  have e := second_eq r p
  rw [forceExcess,← A.mass_eq p,reduced] at e
  rw [reduced]
  linarith only [e]

theorem estimate_bounds (d : Sixth A) (a : MassUV.Law (scalar A) μ) (p : 0 < t) :
    A.rate < estimate A t ∧ estimate A t^2 < A.localMass t^2 + 35/4/t^2 := by
  obtain ⟨ν,r⟩ := reduced_measure d a
  have h := tails d a r
  have u := h.mean r p (MassLaplace.supported.mp (support d a r))
  rw [first_moment r p] at u
  refine ⟨lt_of_mul_lt_mul_right u (reduced_pos A p).le,?_⟩
  have j := h.variance r p (estimate A t)
  rw [first_moment r p,second_moment r p] at j
  apply lt_of_mul_lt_mul_right _ (reduced_pos A p).le
  linarith only [j]

theorem decreasing (d : Sixth A) (a : MassUV.Law (scalar A) μ) :
    StrictAntiOn (estimate A) (Ioi 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _)
  · exact fun _ p => (estimate_diff A p).continuousAt.continuousWithinAt
  intro t p
  have q : 0 < t := interior_subset p
  rw [(estimate_diff A q).deriv]
  exact sub_neg.mpr (estimate_bounds d a q).2

end
end Theory.DampedRadial
