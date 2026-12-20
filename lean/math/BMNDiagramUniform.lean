import math.BMNDiagramProjective
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A uniform integrable power for the regulator limit
-/
namespace Theory.PlaneWave.Diagram
noncomputable section
set_option autoImplicit false

open Real Set

/-- After the projective scale has been integrated, the exponents of
U and F are Σ indices − 3d/2 and d − Σ indices. -/
def kernel (r e U F : ℝ) := U^(-1+(4+r)*e)*F^(-1-(3+r)*e)

variable {x : Point} {U F r e : ℝ}

theorem Sector.decay (s : Sector x U F) (h : inside x)
    (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/24)) :
    (U*F)^(-1-(3+r)*e) ≤ product x ^ (-(7:ℝ)/8) := by
  let t := (-1-(3+r)*e)/4
  obtain ⟨r₀,r₁⟩ := hr
  obtain ⟨e₀,e₁⟩ := he
  have u := product_mem h
  have p := s.pos
  have q := s.forest_pos
  have b : (3+r)*e ≤ 4*(1/24) := mul_le_mul (by linarith) e₁ e₀ (by norm_num)
  have n : t ≤ 0 := by unfold t; nlinarith
  calc
    _ = ((U*F)^4)^t := by
      rw [← rpow_natCast_mul (by positivity : 0 ≤ U*F)]
      norm_num [t]
      ring_nf
    _ ≤ (product x^3)^t :=
      rpow_le_rpow_of_nonpos (pow_pos u.1 _) s.lower n
    _ ≤ _ := by
      rw [← rpow_natCast_mul u.1.le]
      apply rpow_le_rpow_of_exponent_ge u.1 u.2
      unfold t
      norm_num
      linarith

theorem Sector.nonneg (s : Sector x U F) (r e : ℝ) : 0 ≤ kernel r e U F :=
  mul_nonneg (rpow_nonneg s.pos.le _) (rpow_nonneg s.forest_pos.le _)

theorem Sector.bound (s : Sector x U F) (h : inside x)
    (hr : r ∈ Icc (0:ℝ) 1) (he : e ∈ Icc (0:ℝ) (1/24)) :
    kernel r e U F ≤ 8*product x^(-(7:ℝ)/8) := by
  have a := s.pos
  have b := s.forest_pos
  have l := s.decay h hr he
  obtain ⟨r₀,r₁⟩ := hr
  obtain ⟨e₀,e₁⟩ := he
  have k : (7+2*r)*e ≤ 1 :=
    (mul_le_mul (show 7+2*r ≤ 9 by linarith) e₁ e₀ (by norm_num)).trans (by norm_num)
  have v : U^((7+2*r)*e) ≤ 8 := by
    calc
      _ ≤ (8:ℝ)^((7+2*r)*e) := rpow_le_rpow a.le s.upper (by positivity)
      _ ≤ (8:ℝ)^(1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) k
      _ = 8 := rpow_one _
  rw [kernel,show -1+(4+r)*e=(7+2*r)*e+(-1-(3+r)*e) by ring,
    rpow_add a,mul_assoc,← mul_rpow a.le b.le]
  exact mul_le_mul v l (by positivity) (by norm_num)

end
end Theory.PlaneWave.Diagram
