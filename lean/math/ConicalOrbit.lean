import math.ConicalEntropy
import math.ThermalExample

/-!
# A concrete spherical model from forty-eight copies

The two levels are 4s² and s² in actual occupied states. Here L = 16.
The outer coordinate is 24s. Its sphere has areal radius √(1536s).
The logarithmic count per unit s tends to 12π.
-/
namespace Theory.ThermalSphere.Example
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle.Orbit (arrangements incoming)
open ThermalCircle (plus minus)

def μ (s : ℕ) := 5*(s:ℝ)^2/2
def electricDatum (s : ℕ) := 12*(s:ℝ)^2
def horizonArea (s : ℕ) := area 16 (μ s) (electricDatum s) (24*s)

theorem calibrated_iff {g : ℝ} (hg : 0 < g) : Calibrated 48 16 g ↔ g = 128 := by
  rw [calibration (by decide) (by norm_num) hg]
  norm_num [newton,sectionScale]

theorem match_state (s : ℕ) :
    incoming s ∈ arrangements s ∧
    Match 16 128 (plus 48 (incoming s)) (minus 48 (incoming s)) (μ s) (electricDatum s) := by
  refine ⟨ThermalCircle.Orbit.centered s,?_⟩
  rw [Match,mass_eq (by norm_num),gauss (by norm_num) one_pos]
  simp only [incoming,(ThermalCircle.Orbit.charges _ _).1,(ThermalCircle.Orbit.charges _ _).2,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,μ,electricDatum,sectionScale]
  constructor <;> ring

theorem boundary (s : ℕ) (r : ℝ) :
    Escapes 16 (μ s) (electricDatum s) r ↔ 24*(s:ℝ) < r := by
  have a := escape_iff (ThermalCircle.Orbit.family s) (r := r) (by norm_num) one_pos
  rw [show μ s = 8*1*ThermalCircle.mass 16 (4*(s:ℝ)^2) (s^2) by
        unfold μ ThermalCircle.mass; ring,
      show electricDatum s = 4*1*ThermalCircle.angular (4*(s:ℝ)^2) (s^2) by
        unfold electricDatum ThermalCircle.angular; ring]
  exact a

theorem area_value (s : ℕ) (hs : 0 < s) : horizonArea s = 6144*π*s := by
  rw [horizonArea,surface (by norm_num) (by positivity),sectionScale]
  ring

theorem heat (s : ℕ) (hs : 0 < s) :
    thermal 16 128 (24*s) (8*s) = 12*π*s := by
  have a : |8*(s:ℝ)| < 24*(s:ℝ) := by
    rw [abs_of_nonneg (by positivity)]
    exact mul_lt_mul_of_pos_right (by norm_num) (by positivity)
  rw [integrated (by norm_num) (by norm_num) a,sectionScale]
  ring

theorem readings :
    mass 16 128 (μ 1) (electricDatum 1) = 5/16 ∧
    charge 16 128 (μ 1) (electricDatum 1) 24 = 3 ∧
    (∀ T, Regular 16 24 8 T ↔ T = 1/(24*π)) ∧
    voltage 16 24 8 = 1/48 ∧ horizonArea 1 = 6144*π ∧
    thermal 16 128 24 8 = 12*π := by
  have a := heat 1 one_pos
  have b := area_value 1 one_pos
  simp only [Nat.cast_one,mul_one] at a b
  rw [mass_eq (by norm_num),gauss (by norm_num) (by norm_num),a,b,voltage_eq (by norm_num)]
  simp_rw [regular_iff (by norm_num : |(8:ℝ)| < 24) (by norm_num : (0:ℝ) < 16)]
  norm_num [sectionScale,μ,electricDatum,temperature]
  ring

theorem coefficient :
    Tendsto (fun s : ℕ => log ((arrangements s).ncard : ℝ) / (horizonArea s/128)) atTop
      (𝓝 (1/4)) := by
  apply ThermalCircle.Orbit.quarter.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [area_value s hs]
  ring

end
end Theory.ThermalSphere.Example
