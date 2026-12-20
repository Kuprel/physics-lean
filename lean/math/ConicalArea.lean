import math.ConicalEntropy

/-!
# The dimensionless ratio in the growing four-dimensional family

The actual areas in the denominator are integrals of induced metrics
at the escape radii for the scaled charges. The ratio is asymptotic
on the counting side and exact on the gravity side.
-/
namespace Theory.ThermalSphere
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle (growth window logCount microscopic)

def horizonArea (n : ℕ) (L E F : ℝ) :=
  area L (massDatum n E F) (fluxDatum n L E F) (outer n L E F)

variable {n : ℕ} {L E F s : ℝ}

theorem area_value (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) (hs : 0 < s) :
    horizonArea n L (s^2*E) (s^2*F) / newton n L = 4*s*growth n E F := by
  have hd := scale hn hL hE hF hs
  have d := (matching hn hL).mp hd.1
  have h := separated hn hL hE hF
  have t : |s*innerRoot n L E F| < s*outer n L E F := by
    rw [abs_mul,abs_of_pos hs]
    exact mul_lt_mul_of_pos_left h hs
  have b := hd.2.1
  rw [d.1,d.2] at b
  have eq := (unique_boundary hn hL (show 0 < s^2*E by positivity)
    (show 0 < s^2*F by positivity)).mp b
  have a := hd.2.2
  rw [area_law hL (newton_pos hn hL) t,d.1,d.2,eq] at a
  unfold horizonArea
  linear_combination 4 * a

theorem quarter (hn : 0 < n) (hL : 0 < L) (hE : 0 < E) (hF : 0 < F) :
    Tendsto (fun s : ℝ =>
      log ((window hn (s^2*E) (s^2*F)).ncard : ℝ) /
        (horizonArea n L (s^2*E) (s^2*F) / newton n L)) atTop (𝓝 (1/4)) := by
  have g : 0 < growth n E F := by unfold growth; positivity
  have a := (microscopic hn hE hF).2.div_const (4*growth n E F)
  rw [show growth n E F/(4*growth n E F) = 1/4 by field_simp] at a
  apply a.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [area_value hn hL hE hF hs,logCount,div_div]
  ring

end
end Theory.ThermalSphere
