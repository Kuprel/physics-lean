import math.CylinderProjection

/-!
# The angular projector on S³

Haar probability measure fixes all numerical factors. A zonal packet of
degree l has unit norm. Two packets in the same degree have overlap
U_l(x · y)/(l+1). Different degrees are orthogonal even at different poles.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open MeasureTheory EuclideanWord.SU2Haar
open scoped InnerProductSpace Quaternion ComplexConjugate

def wave (l : ℕ) (x y : Sphere) := zonal l (cosine x y)

theorem wave_cont (l : ℕ) (x : Sphere) : Continuous (wave l x) :=
  (zonal_cont l).comp (cosine_cont x)

theorem wave_mul (l : ℕ) (x z y : Sphere) : wave l x (z*y) = wave l (x*y⁻¹) z := by
  unfold wave cosine
  rw [← re_mul_inv, ← re_mul_inv, mul_inv_rev, mul_assoc]

theorem addition (l j : ℕ) (x y : Sphere) :
    ((j:ℝ)+1) * (∫ z, wave l x z * wave j y z ∂haarS) =
      if l = j then wave j x y else 0 := by
  rw [← integral_mul_right_eq_self (fun z => wave l x z * wave j y z) y]
  simp_rw [wave_mul, mul_inv_cancel]
  unfold wave
  simp_rw [pole]
  rw [project j _ _ (zonal_cont l)]
  change zonal j _ * (∫ z, cheb l (z:ℍ).re * cheb j (z:ℍ).re ∂haarS) = _
  rw [char_orth, re_mul_inv]
  split
  · rw [mul_one]; rfl
  · rw [mul_zero]

abbrev Angular := Lp ℂ 2 haarS

theorem wave_mem (l : ℕ) (x : Sphere) : MemLp (fun z => (wave l x z:ℂ)) 2 haarS :=
  (Complex.continuous_ofReal.comp (wave_cont l x)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def axis (l : ℕ) (x : Sphere) : Angular := (wave_mem l x).toLp _

theorem axis_inner (l j : ℕ) (x y : Sphere) :
    ⟪axis l x, axis j y⟫_ℂ = if l = j then (wave j x y:ℂ) / (j+1) else 0 := by
  have h : ⟪axis l x, axis j y⟫_ℂ = ((∫ z, wave l x z * wave j y z ∂haarS):ℝ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [(wave_mem l x).coeFn_toLp, (wave_mem j y).coeFn_toLp] with z hx hy
    unfold axis
    rw [hx, hy, RCLike.inner_apply, Complex.conj_ofReal, Complex.ofReal_mul, mul_comm]
  rw [h]
  have e := addition l j x y
  have d : (j:ℝ)+1 ≠ 0 := by positivity
  rw [mul_comm, ← eq_div_iff d] at e
  rw [e]
  split <;> simp

theorem axis_norm (l : ℕ) (x : Sphere) : ‖axis l x‖ = 1 := by
  have d : (l:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero l
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), axis_inner, ite_eq_left rfl, wave, cosine_self, zonal_pole,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one, div_self d,
    RCLike.one_re, Real.sqrt_one]

theorem axis_orthonormal (x : Sphere) : Orthonormal ℂ (fun l => axis l x) := by
  constructor
  · exact fun l => axis_norm l x
  · exact fun i j h => by simp only [axis_inner, ite_eq_right h]

end
end Theory.Cylinder
