import math.BMNBESGain
import math.BMNBESWeakRoots
import math.BMNBESGaugeLimit

/-!
# The weak limit of every factor in the energy difference
-/
namespace Theory.PlaneWave.BES
noncomputable section
set_option autoImplicit false

open Real Filter Topology Set
open Bethe (freq)

variable {J n : ℕ} {x y : ℝ → ℝ} {a : ℝ}

theorem aspect_limit {α : Type*} {l : Filter α} {K : α → ℕ} {G X : α → ℝ}
    (hx : Tendsto X l (𝓝 a)) (hf : Tendsto (fun i => freq (K i) (G i) (X i)) l (𝓝 1)) :
    Tendsto (fun i => aspectRate (K i) (G i) (X i)) l (𝓝 1) := by
  have c := ((continuous_cos.tendsto _).comp hx).pow 2
  have s := ((continuous_sin.tendsto _).comp hx).pow 2
  have t := (c.add ((hf.pow 2).mul s)).div (hf.mul (((hf.pow 2).mul c).add s))
    (by simp)
  simp only [one_pow,one_mul,cos_sq_add_sin_sq,div_one] at t
  exact t

theorem weak_slope (J : ℕ) (hx : Tendsto x (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun g => slopeFactor J g (x g) (y g)) (𝓝[>] 0) (𝓝 ((J:ℝ)+1)) := by
  have t : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have v := middle_limit (fun _ => J) (fun g => g) hx hy
  have k := aspect_limit (K := fun _ => J) (G := fun g => g) v (weak_freq J t v)
  simpa only [slopeFactor,show (J:ℝ)+2-1=J+1 by ring] using k.const_sub ((J:ℝ)+2)

theorem weak_transfer (J : ℕ) (hx : Tendsto x (𝓝[>] 0) (𝓝 a))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 a)) (ha : sinc a ≠ 0) :
    Tendsto (fun g => transfer J g (x g) (y g)) (𝓝[>] 0)
      (𝓝 (gain (J*a) (J*a) a a 1 1)) := by
  have t : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  exact gain_limit (hx.const_mul _) (hy.const_mul _) hx hy (weak_freq J t hx)
    (weak_freq J t hy) ha zero_lt_one zero_lt_one

theorem weak_series_g (hJ : 0 < J) (hx : Tendsto x (𝓝[>] 0) (𝓝 a)) :
    Tendsto (fun g => series (coupling J g) (x g) (freq J g (x g)) / g) (𝓝[>] 0)
      (𝓝 (factor J*(4*zetaSum 3*sinc a*sinc (2*a)))) := by
  have t : Tendsto (fun g : ℝ => g) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have q := weak_series (weak_h_pos hJ) hx (weak_freq J t hx)
  apply (q.const_mul (factor J)).congr'
  filter_upwards [self_mem_nhdsWithin] with g hg
  have p := factor_pos hJ
  rw [coupling_sq J (show 0 < g from hg).le,div_mul_eq_div_div]
  field_simp

end
end Theory.PlaneWave.BES
