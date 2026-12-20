import math.D3HeightError

/-!
# A projected giant seen at fixed positive height

Take the rank to infinity with the height fixed in the rescaled
droplet chart. No far-field limit occurs in the measured quantity.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open Filter Topology

def interior (N k q : ℕ) (Y : ℝ) := scan N k q (height N Y)

def attenuation (q : ℕ) (a Y : ℝ) := fraction (1-a) Y ^ (q+2)

def coefficientAt (q : ℕ) (a : ℝ) : ℂ :=
  -(-1:ℂ)^q * (Real.sqrt ((1-a)^q / q):ℂ)

def heightProfile (q : ℕ) (a Y : ℝ) : ℂ := (attenuation q a Y:ℂ) * coefficientAt q a

variable {K : ℕ → ℕ} {a Y : ℝ} {q : ℕ}

theorem prediction_limit (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (b : a ≤ 1)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => prediction N (K N) q (height N Y)) atTop
      (𝓝 (heightProfile q a Y)) := by
  have w := (Complex.continuous_ofReal.tendsto _).comp
    (gain_limit h e b (by omega : q ≤ q+2) hy)
  have v := (Complex.continuous_ofReal.tendsto _).comp (dressing_limit u)
  have t := (w.mul (extremal_limit h g e u)).div v (by simp)
  simpa only [Complex.ofReal_one,div_one,prediction,heightProfile,coefficientAt,attenuation]
    using! t

theorem fixed_height (h : ∀ᶠ N in atTop, K N ≤ N) (g : Tendsto K atTop atTop)
    (e : Tendsto (fun N => (K N:ℝ)/N) atTop (𝓝 a)) (b : a ≤ 1)
    (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => interior N (K N) q Y) atTop (𝓝 (heightProfile q a Y)) := by
  have t := error_limit h (g.eventually (eventually_ge_atTop q)) u hy
  simpa only [zero_add,sub_add_cancel,interior] using t.add (prediction_limit h g e b u hy)

theorem maximal_dark (u : 2 ≤ q) (hy : 0 < Y) :
    Tendsto (fun N => interior N N q Y) atTop (𝓝 0) := by
  have e : Tendsto (fun N : ℕ => (N:ℝ)/N) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with N hn
    exact (div_self (by positivity : (N:ℝ) ≠ 0)).symm
  simpa only [heightProfile,coefficientAt,sub_self,zero_pow (by omega : q ≠ 0),zero_div,
    Real.sqrt_zero,Complex.ofReal_zero,mul_zero] using
    fixed_height (K := fun N => N) (.of_forall fun _ => le_rfl) tendsto_id e le_rfl u hy

end
end Theory.Giant.Sea
