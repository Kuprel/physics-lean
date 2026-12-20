import math.ConicalDegeneracy
import math.ConicalOrbit
import math.ThermalCoarse

/-!
# How many occupied states generate the same charged solution?

The reference is an actual state of the tensor product. Fix its full
radial function and signed electric field. The log cardinality of that
exact fiber divided by the scale tends to 12π. The reference and the
state interchanging two copies are distinct members for every s > 0.
-/
namespace Theory.ThermalSphere.Example
noncomputable section
set_option autoImplicit false
open Real Filter Topology
open ThermalCircle.Orbit (incoming exchanged)
open ThermalCircle (plus minus)

def same (s : ℕ) := {u : ThermalCircle.System 48 |
  metricOf 16 u = metricOf 16 (incoming s) ∧ fieldOf 16 u = fieldOf 16 (incoming s)}

theorem energy_pair (s : ℕ) :
    plus 48 (incoming s) = (s:ℝ)^2*4 ∧ minus 48 (incoming s) = (s:ℝ)^2 := by
  simp only [incoming,(ThermalCircle.Orbit.charges _ _).1,(ThermalCircle.Orbit.charges _ _).2,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm (4:ℝ),and_self]

theorem precise (s : ℕ) (u : ThermalCircle.System 48) :
    u ∈ same s ↔ plus 48 u = (s:ℝ)^2*4 ∧ minus 48 u = (s:ℝ)^2 := by
  rw [←(energy_pair s).1,←(energy_pair s).2]
  exact states_iff (E := plus 48 (incoming s)) (F := minus 48 (incoming s))
    (by decide) (by norm_num : (0:ℝ) < 16) u

theorem two (s : ℕ) (hs : 0 < s) :
    incoming s ∈ same s ∧ exchanged s ∈ same s ∧ incoming s ≠ exchanged s := by
  obtain ⟨a,b⟩ := ThermalCircle.Orbit.match_pair s
  exact ⟨⟨rfl,rfl⟩,(precise s _).mpr
    ⟨a.symm.trans (energy_pair s).1,b.symm.trans (energy_pair s).2⟩,
    ThermalCircle.Orbit.different s hs⟩

theorem fiber (s : ℕ) : same s = ThermalCircle.Exact.fixed 48 (s^2*4+1) (s^2*1+1) := by
  ext u
  rw [precise,ThermalCircle.Exact.fixed,Set.mem_ofPred_eq]
  push_cast
  rw [show (s:ℝ)^2*4+1-48/48 = (s:ℝ)^2*4 by ring,
    show (s:ℝ)^2*1+1-48/48 = (s:ℝ)^2 by ring]

theorem cardinal (s : ℕ) : (same s).Finite ∧ 0 < (same s).ncard := by
  have h : (same s).Finite := by
    rw [fiber]
    exact ThermalCircle.Exact.finite (by decide) _ _
  exact ⟨h,(Set.ncard_pos h).mpr ⟨incoming s,rfl,rfl⟩⟩

theorem entropy :
    Tendsto (fun s : ℕ => log ((same s).ncard : ℝ)/s) atTop (𝓝 (12*π)) := by
  simp_rw [fiber]
  have a := ThermalCircle.Exact.high_energy (by decide : 0 < 48)
    (ThermalCircle.Exact.integral 4 1) (ThermalCircle.Exact.integral 1 1)
    (by norm_num) (by norm_num)
  have g : ThermalCircle.growth 48 (↑(4:ℕ)) (↑(1:ℕ)) = 12*π := by
    unfold ThermalCircle.growth
    rw [show (↑(48:ℕ):ℝ)*↑(4:ℕ)/12 = 4^2 by norm_num,
      show (↑(48:ℕ):ℝ)*↑(1:ℕ)/12 = 2^2 by norm_num,
      Real.sqrt_sq (by norm_num),Real.sqrt_sq (by norm_num)]
    ring
  rw [g] at a
  exact a

theorem exact_coefficient :
    Tendsto (fun s : ℕ => log ((same s).ncard : ℝ)/(horizonArea s/128)) atTop (𝓝 (1/4)) := by
  have d := entropy.div_const (48*π)
  rw [show 12*π/(48*π) = 1/4 by field_simp; ring] at d
  apply d.congr'
  filter_upwards [eventually_gt_atTop 0] with s hs
  rw [area_value s hs,div_div]
  ring

end
end Theory.ThermalSphere.Example
