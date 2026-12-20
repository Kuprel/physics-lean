import math.CylinderStress

/-!
# Actual transition probabilities in the two packet models

Both models come with nonzero vectors and a canonical normalization.
In the real ball section, the inverse power of an elementary ratio
gives the transition probability even when the two radii differ.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open PacketFamily EventGeometry.Feedback
open scoped InnerProductSpace ComplexConjugate Quaternion

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def unitVector (x : H) := ((‖x‖:ℂ)⁻¹) • x
def born (x y : H) := Complex.normSq ⟪unitVector x, unitVector y⟫_ℂ

theorem unitVector_norm {x : H} (h : x ≠ 0) : ‖unitVector x‖ = 1 := by
  rw [unitVector, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem born_eq (x y : H) :
    born x y = Complex.normSq ⟪x,y⟫_ℂ / (‖x‖^2 * ‖y‖^2) := by
  rw [born, unitVector, unitVector, inner_smul_left, inner_smul_right,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_inv,
    Complex.normSq_inv, Complex.normSq_ofReal, Complex.normSq_ofReal]
  simp only [sq, div_eq_mul_inv, mul_inv_rev]
  ring

theorem born_range (x y : H) : born x y ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨Complex.normSq_nonneg _, ?_⟩
  rw [born_eq, Complex.normSq_eq_norm_sq]
  by_cases h : ‖x‖^2 * ‖y‖^2 = 0
  · rw [h,div_zero]; exact zero_le_one
  have hp : 0 < ‖x‖^2 * ‖y‖^2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [div_le_iff₀ hp, one_mul, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) _

def weight (s : Site) := 1-‖s.z‖^2

theorem weight_pos (s : Site) : 0 < weight s := by
  have h := s.inside
  unfold weight
  nlinarith [norm_nonneg s.z]

theorem kernel_self (s : Site) : kernel s s = ((weight s:ℂ)^2)⁻¹ := by
  rw [kernel, ratio, cosine_self, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, weight, Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  ring

def law (d : ℕ) (b : ℝ) := (b ^ (2*d))⁻¹

structure Radius where
  r : ℝ
  nonneg : 0 ≤ r
  lt : r < 1

def Radius.site (r : Radius) (x : Sphere) : Site :=
  ⟨r.r, by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg r.nonneg] using r.lt, x⟩

def Radius.factor (r : Radius) := 1-r.r^2

theorem Radius.factor_pos (r : Radius) : 0 < r.factor := by
  unfold factor
  nlinarith [r.nonneg, r.lt]

theorem Radius.weight_site (r : Radius) (x : Sphere) : weight (r.site x) = r.factor := by
  simp [site, weight, factor, abs_of_nonneg r.nonneg]

def base (r s : Radius) (x y : Sphere) :=
  (1-2*(r.r*s.r)*cosine x y+(r.r*s.r)^2)/(r.factor*s.factor)

theorem base_eq (r s : Radius) (x y : Sphere) :
    base r s x y = 1+((r.r-s.r)^2+2*(r.r*s.r)*(1-cosine x y))/(r.factor*s.factor) := by
  rw [base, add_div_eq_mul_add_div _ _ (mul_ne_zero r.factor_pos.ne' s.factor_pos.ne')]
  unfold Radius.factor
  ring

theorem base_ge (r s : Radius) (x y : Sphere) : 1 ≤ base r s x y := by
  rw [base_eq]
  have := r.nonneg
  have := s.nonneg
  have := r.factor_pos
  have := s.factor_pos
  have : 0 ≤ 1-cosine x y := sub_nonneg.mpr (abs_le.mp (cosine_bound x y)).2
  exact le_add_of_nonneg_right (by positivity)

theorem kernel_real (r s : Radius) (x y : Sphere) :
    kernel (r.site x) (s.site y) =
      (((1-2*(r.r*s.r)*cosine x y+(r.r*s.r)^2:ℝ):ℂ))⁻¹ := by
  simp [kernel, ratio, Radius.site]

namespace Model
variable (B : Model H)

def packet (p : ℕ) (s : Site) := state (evolve p (B.pack p)) (some (0,s))

theorem packet_inner (p : ℕ) (s t : Site) :
    ⟪B.packet p s,B.packet p t⟫_ℂ = kernel s t ^ (p+2) := by
  refine (evolve_gram (B.gram p) (some (0,s)) (some (0,t))).trans ?_
  simp [timeKernel, drift_zero, phase]

theorem packet_norm (p : ℕ) (s : Site) :
    ‖B.packet p s‖^2 = law (p+2) (weight s) := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), packet_inner, kernel_self, inv_pow, ← pow_mul]
  change ( _ : ℂ).re = _
  rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
  rfl

theorem packet_ne (p : ℕ) (s : Site) : B.packet p s ≠ 0 := by
  have h : 0 < ‖B.packet p s‖^2 := by
    rw [packet_norm,law]
    have := weight_pos s
    positivity
  exact fun e => by simp [e] at h

theorem normalized (p : ℕ) (s : Site) : ‖unitVector (B.packet p s)‖ = 1 :=
  unitVector_norm (B.packet_ne p s)

def compareAt (p : ℕ) (r s : Radius) (x y : Sphere) :=
  born (B.packet p (r.site x)) (B.packet p (s.site y))

theorem born_real (p : ℕ) (r s : Radius) (x y : Sphere) :
    B.compareAt p r s x y = law (p+2) (base r s x y) := by
  rw [compareAt, born_eq, packet_inner, packet_norm, packet_norm,
    Radius.weight_site, Radius.weight_site, kernel_real,
    map_pow, Complex.normSq_inv, Complex.normSq_ofReal, ← sq,
    inv_pow, ← pow_mul, law, law, law, base, div_pow, mul_pow r.factor, ← mul_inv,
    div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_inv, inv_inv]

end Model

end
end Theory.Cylinder

