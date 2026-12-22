import checks.CheckEnergyReduced
import physics.DampedReadings
import math.LaplaceOrders

/-!
# Strict comparisons and mass bounds from the energy

The limiting rate follows from two readings even when their spacing
varies without bounds. Every such finite estimate exceeds the limit.
-/
namespace WilsonPublicCheck.Energy
noncomputable section
set_option autoImplicit false
open Theory MeasureTheory Set Filter Topology
open YangMills Wilson WilsonResampling WilsonPairing Mirror
open scoped Classical
attribute [local instance] WilsonPublicCheck.compact WilsonPublicCheck.countable

open RadialEnergy Reflected Reflected.EuclideanData WilsonAxes WilsonLaplace
variable {G : {g : GaugeGroup // g.IsSimple}} (M : MatchedModel G)

open DampedRadial Real
variable {s t a u v : ℝ}

theorem all_derivatives (h : a ≤ M.energyRate) (n : ℕ) (p : 0 < t) :
    0 < (-1:ℝ)^n * iteratedDeriv n (fun r => exp (a*r)*transformed M r) t :=
  (tails (admissible M).power (law M) (auxiliary_law M)).adjusted (transform_law M)
    (MassLaplace.supported.mp ((DampedRadial.threshold (admissible M).power (law M)
      (auxiliary_law M)).mpr h)) n p

theorem strict_envelope (p : 0 < s) (h : s < t) :
    exp (M.energyRate*t) * transformed M t < exp (M.energyRate*s) * transformed M s := by
  have w := (transform_law M).translate
    (MassLaplace.supported.mp (DampedRadial.support (admissible M).power (law M)
      (auxiliary_law M)))
  have k : StrictAntiOn (fun r => exp (M.energyRate*r)*transformed M r) (Ioi 0) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioi _)
    · exact fun _ q => (w.derivative q).continuousAt.continuousWithinAt
    intro y b
    have v : 0 < y := interior_subset b
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,pow_one,neg_one_mul,neg_pos] using
      all_derivatives M (le_refl M.energyRate) 1 v
  exact k p (p.trans h) h

theorem coefficient_below (p : 0 < s) :
    coefficient M < exp (M.energyRate*s) * transformed M s := by
  refine lt_of_le_of_lt ?_ (strict_envelope M p (lt_add_one s))
  have j : Tendsto (fun r => exp (M.energyRate*r)*transformed M r) atTop
      (𝓝 (coefficient M)) := by
    apply (residue M).congr
    intro r
    rw [transformed,mul_assoc]
  apply le_of_tendsto j
  filter_upwards [eventually_gt_atTop (s+1)] with _ h using
    (strict_envelope M (by positivity) h).le

def corrected := estimate M.radialData

theorem corrected_bounds (p : 0 < t) :
    M.energyRate < corrected M t ∧ corrected M t^2 < M.effectiveMass t^2 + 35/4/t^2 :=
  estimate_bounds (admissible M).power (law M) p

theorem corrected_strict : StrictAntiOn (corrected M) (Ioi 0) :=
  decreasing (admissible M).power (law M)

theorem corrected_limit : Tendsto (corrected M) atTop (𝓝 M.energyRate) :=
  estimate_limit _

theorem corrected_origin :
    Tendsto (fun t => t*corrected M t) (𝓝[>] 0) (𝓝 (9/2:ℝ)) := by
  have j := ((M.radialData.scaled_x M.uv_excess).div M.uv_excess M.amplitude_positive.ne').sub_const
    (7/2:ℝ)
  rw [mul_div_cancel_right₀ _ M.amplitude_positive.ne',show (8:ℝ)-7/2 = 9/2 by norm_num] at j
  apply j.congr'
  filter_upwards [self_mem_nhdsWithin] with t p
  have h : 0 < t := p
  have v := M.radialData.pos t h
  rw [corrected,estimate,Pi.div_apply]
  field_simp

def two_readings (s t : ℝ) := (log (transformed M s) - log (transformed M t))/(t-s)

theorem readings_eq (p : 0 < s) (h : s < t) : two_readings M s t = DampedRadial.two M.radialData s t := by
  rw [two_readings,transformed_eq M p,transformed_eq M (p.trans h),DampedRadial.two]

theorem readings_bounds (p : 0 < s) (h : s < t) :
    M.energyRate < corrected M t ∧ corrected M t < two_readings M s t ∧
      two_readings M s t < corrected M s := by
  rw [readings_eq M p h]
  exact ⟨(corrected_bounds M (p.trans h)).1,bracket (admissible M).power (law M) p h⟩

theorem readings_later (p : 0 < s) (h : s < t) (q : u < v)
    (i : s ≤ u) (j : t ≤ v) (b : s < u ∨ t < v) :
    two_readings M u v < two_readings M s t := by
  rw [readings_eq M (p.trans_le i) q,readings_eq M p h]
  exact later (admissible M).power (law M) p h q i j b

theorem readings_limit {ι : Type*} {l : Filter ι} {S T : ι → ℝ} (w : Tendsto S l atTop)
    (h : ∀ᶠ i in l, S i < T i) :
    Tendsto (fun i => two_readings M (S i) (T i)) l (𝓝 M.energyRate) := by
  apply (two_limit (admissible M).power (law M) w h).congr'
  filter_upwards [w.eventually (eventually_gt_atTop 0),h] with _ p q using
    (readings_eq M p q).symm

end
end WilsonPublicCheck.Energy

#print axioms WilsonPublicCheck.Energy.all_derivatives
#print axioms WilsonPublicCheck.Energy.strict_envelope
#print axioms WilsonPublicCheck.Energy.coefficient_below
#print axioms WilsonPublicCheck.Energy.corrected
#print axioms WilsonPublicCheck.Energy.corrected_bounds
#print axioms WilsonPublicCheck.Energy.corrected_strict
#print axioms WilsonPublicCheck.Energy.corrected_limit
#print axioms WilsonPublicCheck.Energy.corrected_origin
#print axioms WilsonPublicCheck.Energy.two_readings
#print axioms WilsonPublicCheck.Energy.readings_eq
#print axioms WilsonPublicCheck.Energy.readings_bounds
#print axioms WilsonPublicCheck.Energy.readings_later
#print axioms WilsonPublicCheck.Energy.readings_limit
