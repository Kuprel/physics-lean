import math.ModeClocks

/-!
# The saturated wave is a monomial on the disk

In global coordinates the disk variable is
sech ρ cos θ exp(i(ψ−t)). It packages the normalizable AdS falloff
and the extremal spherical harmonic.
-/
namespace Theory.KaluzaKlein
noncomputable section
set_option autoImplicit false
open AdSNormal Set

def angle (s : ℝ) := Complex.exp ((s:ℂ)*Complex.I)
def edge (y t φ : ℝ) := (Real.sqrt y:ℂ) * angle (φ-t)
def disk (p : Point) := (Real.sqrt p.1.1:ℂ) * edge p.2.1 p.1.2.1 p.2.2.1

theorem angle_norm (s : ℝ) : ‖angle s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem disk_norm {p : Point} (hp : Inside p) : ‖disk p‖^2 = p.1.1 * p.2.1 := by
  rw [disk,edge,norm_mul,norm_mul,angle_norm,mul_one,mul_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,Real.sq_sqrt hp.1.1.le,Real.sq_sqrt hp.2.2.1.1.le]

theorem inside_disk {p : Point} (hp : Inside p) : ‖disk p‖ < 1 := by
  have e : ‖disk p‖^2 < 1 := by
    rw [disk_norm hp]
    exact mul_lt_one_of_nonneg_of_lt_one_left hp.1.1.le hp.1.2 hp.2.2.1.2.le
  nlinarith

theorem zero_poly (b a y : ℝ) : poly b a 0 y = 1 := by simp [poly,coeff]

theorem root_power (j : ℕ) {x : ℝ} (h : 0 ≤ x) :
    x^((j:ℝ)/2) = Real.sqrt x ^ j := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast h]
  congr 1
  ring

theorem ground_three (q : ThreePoint) : three (0,0,0) q = 1 := by
  simp [three,product,angular,powers,turn,phase,zero_poly]

theorem light_profile (j : ℕ) {p : Point} (hp : Inside p) :
    scalar (primary j) p =
      (Real.sqrt p.1.1:ℂ)^(j+2) * phase (↑(j+2:ℕ)) p.1.2.1 *
      ((Real.sqrt p.2.1:ℂ)^(j+2) * turn (↑(j+2:ℕ)) p.2.2.1) := by
  have d : dimension (primary j) = j+2 := by rw [dimension,primary_k]; rfl
  rw [scalar,d]
  simp only [wave,primary,globalMode,product,five,ground_three,
    deg3,Int.natAbs_zero,Int.natAbs_natCast,mul_zero,zero_add,Nat.cast_zero,mode,
    envelope,angular,powers,zero_poly,zero_div,Real.rpow_zero,mul_one,
    root_power _ hp.1.1.le,root_power _ hp.2.2.1.1.le,Complex.ofReal_pow]

theorem combine_phases (k : ℕ) (t φ : ℝ) :
    phase k t * turn k φ = angle (φ-t)^k := by
  simp only [turn,phase,angle,← Complex.exp_add,← Complex.exp_natCast_mul,
    Complex.ofReal_sub,Complex.ofReal_neg,Int.cast_natCast,Complex.ofReal_natCast]
  congr 1
  ring

theorem profile (j : ℕ) {p : Point} (hp : Inside p) :
    scalar (primary j) p = disk p ^ (j+2) := by
  rw [light_profile j hp,disk,edge,mul_pow,mul_pow,← combine_phases]
  ring

end
end Theory.KaluzaKlein
