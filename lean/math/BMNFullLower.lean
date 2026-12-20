import math.BMNFullChain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Separating high modes of the two-loop polynomial
-/
namespace Theory.PlaneWave.FullTrace
noncomputable section
set_option autoImplicit false

open Real Comparison
variable {J m : ℕ} {g : ℝ}

theorem kinetic_lower (hJ : 2 ≤ J) (hm : 2*m ≤ J) (hg : 0 < g) :
    (g/π^2)*(m:ℝ)^2 ≤ kinetic J g m := by
  have u : 1 ≤ (J:ℝ) := by exact_mod_cast (show 1 ≤ J by omega)
  have t := mul_le_sin (by unfold angle; positivity : 0 ≤ angle J m) (angle_lt hm).le
  have p : (m:ℝ) ≤ J*sin (angle J m) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg J))
    rw [angle]
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  rw [kinetic,firstCoeff]
  have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg m) p 2)
    (by positivity : 0 ≤ g/π^2)
  exact a.trans_eq (by ring)

theorem away {p e : ℝ} (hp : 16 ≤ p) (he : |e| ≤ p) :
    p^2/8 ≤ -(p - p^2/4 - e) := by
  nlinarith [neg_le_abs e]

theorem high_bound {p e : ℝ} (hp : 16 ≤ p) (he : |e| ≤ p) (x : ℝ) :
    (p - p^2/4 - e) ≠ 0 ∧
    |(p*cos x)^2/(p - p^2/4 - e) + 4*cos x^2| ≤ 64/p := by
  have h : 0 < p := by linarith
  have b : 0 < p^2/8 := by positivity
  have a := away hp he
  have k : p-p^2/4-e < 0 := by linarith
  have w : |cos x|^2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_one x) 2
  refine ⟨k.ne,?_⟩
  rw [show (p*cos x)^2/(p - p^2/4 - e) + 4*cos x^2 =
      4*(p-e)*cos x^2/(p - p^2/4 - e) by
        rw [eq_div_iff k.ne,add_mul,div_mul_cancel₀ _ k.ne]
        ring,abs_div,abs_of_neg k,
    abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<4)]
  have l : |p-e| ≤ 2*p := (abs_sub p e).trans (by rw [abs_of_pos h]; linarith)
  calc
    _ ≤ (4*(2*p)*1)/(p^2/8) := by gcongr
    _ = _ := by field_simp; ring

end
end Theory.PlaneWave.FullTrace
