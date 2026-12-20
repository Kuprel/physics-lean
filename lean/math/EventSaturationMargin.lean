import Mathlib

/-!
# A perturbation tangent to equality in the radial null condition

The multiplier of the optical weight is 1 + f. For the given halo,
outward decrease of the radial factor requires
1 + f + (r³ + r) f' ≥ 0.
The linear and quadratic coefficients of f are chosen so that
the constant and linear terms in this expression vanish at r = 20.
-/
namespace Theory.EventGeometry.Spherical.Radial.Perturb
noncomputable section
open Real Set Filter Topology

namespace Saturation

def P (t : ℝ) := (20+t)^3+(20+t)
def b₁ : ℝ := 601/8020^2
def b (t : ℝ) := -1/8020+b₁*t

theorem rangeP {t : ℝ} (h : |t| ≤ 1) : 0 < P t ∧ P t ≤ 10000 := by
  obtain ⟨u,v⟩ := abs_le.mp h
  have a : 19 ≤ 20+t := by linarith
  have c : 20+t ≤ 21 := by linarith
  unfold P
  exact ⟨by have : 0 < 20+t := by linarith
            positivity,
    by linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ 20+t) c 3,c]⟩

theorem rangeB {t : ℝ} (h : |t| ≤ 1) : b t < 0 ∧ |b t| ≤ 1 := by
  rw [b,b₁,abs_le]
  obtain ⟨u,v⟩ := abs_le.mp h
  refine ⟨?_,?_,?_⟩ <;> linarith

theorem grazing {t : ℝ} (h : |t| ≤ 1) : 0 ≤ 1+t*b t + P t*(b t+t*b₁) := by
  have a : 1+t*b t + P t*(b t+t*b₁) =
      t^2*(601*2403-8020*60+(1202*60-8020)*t+1202*t^2)/8020^2 := by
    unfold b b₁ P
    ring
  rw [a]
  have c : 0 ≤ 601*2403-8020*60+(1202*60-8020)*t+1202*t^2 := by
    linarith only [(abs_le.mp h).1,sq_nonneg t]
  positivity

def fade (n : ℕ) (t : ℝ) := 1/(1+n*t^2)

theorem rangeFade (n : ℕ) (t : ℝ) : 0 < fade n t ∧ fade n t ≤ 1 := by
  rw [fade]
  exact ⟨by positivity,div_le_one_of_le₀ (le_add_of_nonneg_right (by positivity)) (by positivity)⟩

theorem fade_limit {t : ℝ} (h : t ≠ 0) :
    Tendsto (fun n => fade n t) atTop (𝓝 0) := by
  have k : Tendsto (fun n : ℕ => (n:ℝ)*t^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sq_pos_of_ne_zero h)
  exact tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun _ =>
    le_add_of_nonneg_left zero_le_one) k)

theorem fade_deriv (n : ℕ) (t : ℝ) :
    HasDerivAt (fade n) (-2*n*t*fade n t ^ 2) t := by
  have d := (((hasDerivAt_id' t).pow 2).const_mul (n:ℝ)).const_add 1
  apply ((hasDerivAt_const t (1:ℝ)).div d
    (by positivity : 1+n*t^2 ≠ (0:ℝ))).congr_deriv
  norm_num [fade]
  ring

theorem small_fade (n : ℕ) (t : ℝ) : (n:ℝ)*|t*fade n t|^2 ≤ 1 := by
  rw [sq_abs,mul_pow,fade,div_pow,← mul_assoc,← mul_div_assoc,one_pow,mul_one]
  rw [div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ((n:ℝ)*t^2),show 0 ≤ (n:ℝ)*t^2 by positivity]

end Saturation

end
end Theory.EventGeometry.Spherical.Radial.Perturb
