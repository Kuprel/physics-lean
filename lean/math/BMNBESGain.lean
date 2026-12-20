import math.BMNBESSecant
import math.BMNBetheBand

/-!
# An exact identity for the energy shift caused by the dressing phase
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology
open Bethe (energy freq band waveNumber)

/-- u = Jx, v = Jy. This expression stays regular as both momenta vanish. -/
def gain (u v x y w z : ℝ) :=
  -4 * (u/π) * ((u+v)/π) * sinc (x+y) * sinc (x-y) * (u/π*sinc x)^4 /
    (sinc x * (w+1)^3 * (w+z))

def transfer (J : ℕ) (g x y : ℝ) :=
  gain (J*x) (J*y) x y (freq J g x) (freq J g y)

variable {J n : ℕ} {g x y : ℝ}

theorem gain_limit {α : Type*} {l : Filter α} {U V X Y W Z : α → ℝ} {u v w z : ℝ}
    (hu : Tendsto U l (𝓝 u)) (hv : Tendsto V l (𝓝 v)) (hx : Tendsto X l (𝓝 x))
    (hy : Tendsto Y l (𝓝 y)) (hw : Tendsto W l (𝓝 w)) (hz : Tendsto Z l (𝓝 z))
    (hs : sinc x ≠ 0) (a : 0 < w) (b : 0 < z) :
    Tendsto (fun i => gain (U i) (V i) (X i) (Y i) (W i) (Z i)) l
      (𝓝 (gain u v x y w z)) := by
  have s := (continuous_sinc.tendsto _).comp hx
  have p := (continuous_sinc.tendsto _).comp (hx.add hy)
  have q := (continuous_sinc.tendsto _).comp (hx.sub hy)
  have m := hu.div_const π
  exact (((((m.const_mul (-4)).mul ((hu.add hv).div_const π)).mul p).mul q).mul
    ((m.mul s).pow 4)).div ((s.mul ((hw.add_const 1).pow 3)).mul (hw.add hz))
      (mul_ne_zero (mul_ne_zero hs (by positivity)) (by positivity))

theorem transfer_eq (J : ℕ) (g x y : ℝ) :
    transfer J g x y =
      -4*x*((J:ℝ)/π)^2*sin (x+y)*sinc (x-y)*band J x^2 /
        (sinc x*(freq J g x+1)^3*(freq J g x+freq J g y)) := by
  rw [transfer,gain,band,waveNumber,← Bethe.sinc_identity x,← Bethe.sinc_identity (x+y)]
  ring

theorem phase_eq (J : ℕ) (hg : 0 ≤ g) (x : ℝ) :
    phase (coupling J g) x (freq J g x) =
      g^2*(-2*x)*band J x^2/(sinc x*(freq J g x+1)^3) *
        series (coupling J g) x (freq J g x) := by
  have a := Bethe.freq_pos J hg x
  rw [phase,extra,Bethe.ratio,Bethe.freq_shift J hg,div_mul_eq_div_div]
  field_simp

theorem energy_difference (J : ℕ) (hg : 0 ≤ g) (x y : ℝ) :
    (energy J g x-energy J g y)*(freq J g x+freq J g y) =
      2*g*((J:ℝ)/π)^2*(x-y)*sinc (x-y)*sin (x+y) := by
  rw [energy,energy]
  linear_combination 2*Bethe.freq_sq J hg x - 2*Bethe.freq_sq J hg y + 2*g*Bethe.band_diff J x y

theorem Solution.energy_difference (hx : Solution J n g x) (hy : Bethe.Solution J n g 0 y)
    (hg : 0 ≤ g) :
    (energy J g x-energy J g y)*slopeFactor J g x y =
      g^3*transfer J g x y*series (coupling J g) x (freq J g x) := by
  have h := hx.compare hy hg
  have a := Bethe.freq_pos J hg x
  have b := Bethe.freq_pos J hg y
  rw [phase_eq J hg] at h
  rw [← mul_right_inj' (show freq J g x + freq J g y ≠ 0 by positivity),
    ← mul_assoc, mul_comm _ (energy J g x-energy J g y), BES.energy_difference J hg,
    transfer_eq,div_mul_eq_div_div,← mul_assoc (freq J g x+freq J g y),
    mul_left_comm (freq J g x+freq J g y) (g^3),mul_div_cancel₀ _ (by positivity)]
  linear_combination 2*g*((J:ℝ)/π)^2*sinc (x-y)*sin (x+y)*h

end
end Theory.PlaneWave.BES
