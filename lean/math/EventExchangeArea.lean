import math.EventExchangeGrowth
import math.EventExchangeLog

/-!
# Entropy growth along arbitrary fine relative mass gaps

The upper mass fixes the temperature for a stationary emission
comparison. Its relative difference from the adjacent lower mass
must tend to zero. No uniform area spacing or entropy function
is assumed. Units have light speed and Planck's constant one.
-/
namespace Theory.EventGeometry.Entropy
noncomputable section
open Real Set Filter Topology

structure Ladder (G : ℝ) where
  gravity : 0 < G
  mass : ℕ → ℝ
  pos : ∀ n, 0 < mass n
  grows : ∀ n, mass n < mass (n+1)
  large : Tendsto mass atTop atTop
  fine : Tendsto (fun n => step mass n/mass (n+1)) atTop (𝓝 0)

namespace Ladder
variable {G : ℝ} (L : Ladder G)

def gap (n : ℕ) := step L.mass n
def z (n : ℕ) := 8*π*G*L.mass (n+1)*L.gap n
def area (n : ℕ) := 4*π*(2*G*L.mass n)^2
def units (n : ℕ) := L.area n/G

theorem gap_pos (n) : 0 < L.gap n := sub_pos.mpr (L.grows n)
theorem z_pos (n) : 0 < L.z n := by
  have h := L.gravity
  have a := L.pos (n+1)
  have b := L.gap_pos n
  unfold z
  positivity

theorem units_eq (n) : L.units n = 16*π*G*L.mass n^2 := by
  have h := L.gravity
  rw [units,area]
  field_simp
  ring

theorem far : Tendsto L.units atTop atTop := by
  have h := L.gravity
  simp_rw [show L.units = fun n => 16*π*G*L.mass n^2 from funext L.units_eq]
  exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp L.large).const_mul_atTop (by positivity)

theorem inc (n) : 0 < step L.units n := by
  have h := L.gravity
  rw [step,L.units_eq,L.units_eq,← mul_sub]
  have r := sub_pos.mpr (pow_lt_pow_left₀ (L.grows n) (L.pos n).le (by decide : 2 ≠ 0))
  positivity

theorem correct (n) : step L.units n/4 = L.z n - 4*π*G*L.gap n^2 := by
  rw [step,L.units_eq,L.units_eq,z,gap,step]
  ring

theorem scale (n) : step L.units n/L.z n =
    4 - 2*(L.gap n/L.mass (n+1)) := by
  have a := L.pos (n+1)
  have b := L.z_pos n
  rw [div_eq_iff b.ne']
  have e := L.correct n
  rw [z] at e ⊢
  field_simp
  linarith only [e]

theorem assemble {s : ℕ → ℝ}
    (a : Tendsto (fun n => step s n / L.z n) atTop (𝓝 1)) :
    Tendsto (fun n => s n / L.units n) atTop (𝓝 (1/4)) := by
  apply growth L.inc L.far
  have b := (L.fine.const_mul 2).const_sub 4
  rw [mul_zero,sub_zero] at b
  apply (a.div b (by norm_num : (4:ℝ) ≠ 0)).congr
  intro n
  change step s n / L.z n / (4-2*(L.gap n/L.mass (n+1))) = _
  rw [← L.scale,div_div_div_cancel_right₀ (L.z_pos n).ne']

end Ladder

end
end Theory.EventGeometry.Entropy
