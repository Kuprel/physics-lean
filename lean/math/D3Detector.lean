import math.FilteredDet
import math.HusimiSlope
import math.D3FarField

/-!
# A plane measurement on unprojected and projected configurations

Work in the norm of signed tables. On constrained inputs this
coincides with the derivative reading of the bulk scalar.
-/
namespace Theory.Giant.Sea
noncomputable section
set_option autoImplicit false
open MatrixOscillator CompletedFock Husimi Droplet.Multipole
open scoped InnerProductSpace ComplexConjugate

variable {N k : ℕ} {y : ℝ} {f g u : ℂ → ℂ}

def liftPlane (N : ℕ) : Table N →ₗ[ℂ] MatrixOscillator.Poly (Fin N) := unitFactor N • expand N

theorem plane_gram (x w : Table N) :
    ⟪embed (liftPlane N x),embed (liftPlane N w)⟫_ℂ =
      ⟪signal N x,signal N w⟫_ℂ := by
  have a := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (sea_vector_ne N))
  rw [liftPlane,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,
    inner_smul_left,inner_smul_right,← gram,inner_self_eq_norm_sq_to_K,
    unitFactor,Complex.conj_ofReal,Complex.ofReal_inv]
  simp only [RCLike.ofReal_eq_complex_ofReal]
  field_simp

theorem plane_norm (x : Table N) : ‖embed (liftPlane N x)‖ = ‖signal N x‖ := by
  have a := plane_gram x x
  simp only [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at a
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast a)

def sensor (f : ℂ → ℂ) (x w : Table N) :=
  conj (form f (liftPlane N x) (liftPlane N w))

theorem sensor_bound (x w : Table N) {B : ℝ} (hb : ∀ z, ‖f z‖ ≤ B) :
    ‖sensor f x w‖ ≤ B * N * ‖signal N x‖ * ‖signal N w‖ := by
  rw [sensor,Complex.norm_conj,← plane_norm,← plane_norm]
  exact form_bound _ _ hb

theorem sensor_add (hf : Test f) (x v w : Table N) :
    sensor f (x+v) w = sensor f x w + sensor f v w := by
  rw [sensor,map_add,form_add hf,map_add]
  rfl

theorem sensor_scale (f : ℂ → ℂ) (x w : Table N) (c : ℂ) :
    sensor f (c • x) w = c * sensor f x w := by
  rw [sensor,map_smul,form_scalar,map_mul,starRingEnd_self_apply]
  rfl

theorem sensor_mix (hf : Test f) (hg : Test g) (x w : Table N) (a b : ℂ) :
    sensor (fun z => a*f z + b*g z) x w = conj a * sensor f x w + conj b * sensor g x w := by
  rw [sensor,form_combine hf hg,map_add,map_mul,map_mul]
  rfl

theorem sensor_rise (e : Derivatives f g u) (x : Table N) (w : constrained N) :
    sensor f (rise N 1 x) w.val = sensor g x w.val := by
  have a : liftPlane N (rise N 1 x) = Slater.power N 1 * liftPlane N x := by
    rw [liftPlane,LinearMap.smul_apply,LinearMap.smul_apply,rise_formula,mul_smul_comm]
  have b : Slater.down N 1 (liftPlane N w.val) = 0 := by
    rw [liftPlane,LinearMap.smul_apply,map_smul,← fall_formula,show fall N 1 w.val = 0 from w.property,
      map_zero,smul_zero]
  rw [sensor,a,e.centered _ _ b]
  rfl

theorem sensor_measured [NeZero N] (h : k ≤ N) (q : ℕ) (hy : 0 < y) :
    sensor (filterMode q (q+2) y) (physical N k h).val (physical N (k-q) (by omega)).val =
      measured N k q h y := by
  rw [measured_eq h q hy,giant,giant,← inner_conj_symm,sensor,form]
  apply congrArg (starRingEnd ℂ)
  rw [← div_eq_inv_mul,div_eq_iff (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    mul_comm _ (Real.pi:ℂ)]
  exact (mode_pair (solve N (physical N k h)) (solve N (physical N (k-q) (by omega))) q true hy).symm

end
end Theory.Giant.Sea
