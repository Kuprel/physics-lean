import math.DropletJet

/-!
# Uniform majorants at positive height

The constants can depend on the height and the order. No moments
of the density are needed for differentiating inside the half-space.
-/
namespace Theory.Droplet.Multipole
noncomputable section
set_option autoImplicit false
open Complex

variable {a b c y : ℝ} {d : ℂ}

theorem coordinate_bound (hy : 0 < y) (hc : y*|c| ≤ den a b y) :
    ‖-(c:ℂ)/(den a b y:ℂ)‖ ≤ 1/y := by
  rw [norm_div,norm_neg,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (den_pos a b hy),div_le_div_iff₀ (den_pos a b hy) hy,one_mul,mul_comm]
  exact hc

theorem ray_bound (hy : 0 < y) (a b : ℝ) : ‖ray a b y‖ ≤ 2*(1/y) := by
  have hb : y*|b| ≤ den a b y := by rw [den_flip]; exact cross_le _ _ _
  have e : ray a b y = -(a:ℂ)/(den a b y:ℂ) + (-(b:ℂ)/(den a b y:ℂ))*I := by
    rw [ray,offset]
    ring
  rw [e,two_mul]
  refine (norm_add_le _ _).trans (add_le_add (coordinate_bound hy (cross_le a b y)) ?_)
  rw [norm_mul,norm_I,mul_one]
  exact coordinate_bound hy hb

def major (k : ℕ) (y : ℝ) := 1/y^2 * (2*(1/y))^k
def majorSlope (k : ℕ) (y : ℝ) :=
  4*(1/y)*(1/y^2)*(2*(1/y))^k +
    1/y^2 * (k*(2*(1/y))^(k-1) * (1/y^2 + 2*(1/y)*(2*(1/y))))

theorem base_bound (hy : 0 < y) (a b : ℝ) : ‖(base a b y:ℂ)‖ ≤ 1/y^2 := by
  rw [norm_real,Real.norm_eq_abs]
  exact bound_base a b hy

theorem jet_bound (k : ℕ) (hy : 0 < y) (a b : ℝ) :
    ‖jet k a b y‖ ≤ major k y := by
  rw [jet,norm_mul,norm_pow,major]
  exact mul_le_mul (base_bound hy a b) (pow_le_pow_left₀ (norm_nonneg _) (ray_bound hy a b) _)
    (by positivity) (by positivity)

theorem slope_bound (k : ℕ) (hy : 0 < y) (hd : ‖d‖ = 1) (hc : y*|c| ≤ den a b y) :
    ‖slope k d c a b y‖ ≤ majorSlope k y := by
  have l := coordinate_bound hy hc
  have r := ray_bound hy a b
  have v := base_bound hy a b
  have p : ‖-d/(den a b y:ℂ)‖ ≤ 1/y^2 := by
    rw [norm_div,norm_neg,hd,norm_real,Real.norm_eq_abs,abs_of_pos (den_pos a b hy)]
    exact one_div_le_one_div_of_le (by positivity) (vertical_le a b y)
  have w : ‖-d/(den a b y:ℂ) + 2*(-(c:ℂ)/(den a b y:ℂ))*ray a b y‖ ≤
      1/y^2 + 2*(1/y)*(2*(1/y)) := by
    refine (norm_add_le _ _).trans (add_le_add p ?_)
    rw [norm_mul,norm_mul,Complex.norm_ofNat]
    gcongr
  dsimp only [slope,majorSlope]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_natCast]
  gcongr

end
end Theory.Droplet.Multipole
