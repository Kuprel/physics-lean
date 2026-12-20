import math.EuclideanWordSU2Haar
import math.CylinderZonal

/-!
# Projection onto angular waves on the three-sphere

The normalized surface measure is the angular image of volume on the
quaternion ball. We extend its exponential convolution identity to all
continuous functions of the cosine of the angle by polynomial density.
-/
namespace Theory.Cylinder
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real EuclideanWord.SU2Haar
open scoped InnerProductSpace Quaternion

abbrev Sphere := SU2

def cosine (x y : Sphere) : ℝ := ⟪(x:ℍ),(y:ℍ)⟫_ℝ

theorem cosine_bound (x y : Sphere) : |cosine x y| ≤ 1 := by
  simpa only [cosine, norm_su2, mul_one] using abs_real_inner_le_norm (x:ℍ) (y:ℍ)

theorem cosine_self (x : Sphere) : cosine x x = 1 := by
  rw [cosine, real_inner_self_eq_norm_sq, norm_su2, one_pow]

theorem cosine_comm (x y : Sphere) : cosine x y = cosine y x :=
  real_inner_comm _ _

theorem cosine_cont (x : Sphere) : Continuous (cosine x) :=
  continuous_const.inner continuous_subtype_val

theorem pole (x : Sphere) : cosine 1 x = (x:ℍ).re := by
  rw [cosine_comm, cosine, re_eq_inner]
  rfl

private abbrev interval := Icc (exp (-2)) 1

private def coord (x z : Sphere) : interval :=
  ⟨exp (cosine x z-1), by
    have h := abs_le.mp (cosine_bound x z)
    exact ⟨exp_le_exp.mpr (by linarith), exp_le_one_iff.mpr (by linarith)⟩⟩

private theorem coord_cont (x : Sphere) : Continuous (coord x) :=
  ((cosine_cont x).sub continuous_const).rexp.subtype_mk _

private def test (j : ℕ) (x : Sphere) (f : C(interval, ℝ)) :=
  ∫ z, f (coord x z) * (coord x z:ℝ) * zonal j (z:ℍ).re ∂haarS

theorem zonal_cont (j : ℕ) : Continuous (zonal j) := cheb_cont j

private theorem test_cont (j : ℕ) (x : Sphere) : Continuous (test j x) := by
  have h : Continuous (Function.uncurry fun (f : C(interval, ℝ)) (z : Sphere) =>
      f (coord x z) * (coord x z:ℝ) * zonal j (z:ℍ).re) := by
    exact ((continuous_fst.eval ((coord_cont x).comp continuous_snd)).mul
      (continuous_subtype_val.comp ((coord_cont x).comp continuous_snd))).mul
        ((zonal_cont j).comp (Quaternion.continuous_re.comp
          (continuous_subtype_val.comp continuous_snd)))
  let F : C(C(interval, ℝ) × Sphere, ℝ) :=
    ⟨_, h⟩
  let av : C(Sphere, ℝ) →L[ℝ] ℝ :=
    (L1.integralCLM' ℝ).comp (ContinuousMap.toLp 1 haarS ℝ)
  have he (f : C(Sphere, ℝ)) : av f = ∫ z, f z ∂haarS := by
    change L1.integralCLM' ℝ (ContinuousMap.toLp 1 haarS ℝ f) = _
    rw [← L1.integral_eq', L1.integral_eq_integral]
    exact integral_congr_ae (ContinuousMap.coeFn_toLp haarS f)
  have eq : test j x = av ∘ F.curry := funext fun f => (he (F.curry f)).symm
  rw [eq]
  exact av.continuous.comp F.curry.continuous

private theorem test_poly (j : ℕ) (x : Sphere) (P : Polynomial ℝ) :
    test j x (P.toContinuousMapOn interval) =
      (∑ n ∈ Finset.range (P.natDegree+1), P.coeff n * lam (n+1) j) * zonal j (x:ℍ).re := by
  have h (z : Sphere) (n : ℕ) : (coord x z:ℝ)^n * (coord x z:ℝ) = wt (n+1) (x*z⁻¹) := by
    rw [← pow_succ]
    dsimp only [coord, wt]
    rw [re_mul_inv, ← Real.exp_nat_mul]
    push_cast
    rfl
  have hi (n : ℕ) : Integrable (fun z : Sphere =>
      P.coeff n * (wt (n+1) (x*z⁻¹) * zonal j (z:ℍ).re)) haarS := by
    have hc : Continuous (fun z : Sphere =>
        P.coeff n * (wt (n+1) (x*z⁻¹) * zonal j (z:ℍ).re)) :=
      continuous_const.mul (((wt_cont _).comp (continuous_const.mul continuous_inv)).mul
        ((zonal_cont j).comp (Quaternion.continuous_re.comp continuous_subtype_val)))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold test
  change (∫ z, P.eval (coord x z:ℝ) * (coord x z:ℝ) * zonal j (z:ℍ).re ∂haarS) = _
  simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_mul,
    mul_assoc (P.coeff _) _ (coord x _:ℝ), h, mul_assoc (P.coeff _)]
  rw [integral_finsetSum _ (fun n _ => hi n)]
  apply Finset.sum_congr rfl
  intro n _
  rw [integral_const_mul]
  exact congrArg (fun v => P.coeff n * v) (weight_char (by positivity : 0 < (n:ℝ)+1) j x)

private theorem test_projection (j : ℕ) (x : Sphere) (f : C(interval, ℝ)) :
    ((j:ℝ)+1) * test j x f = zonal j (x:ℍ).re * test j 1 f := by
  have h : IsClosed {g : C(interval, ℝ) |
      ((j:ℝ)+1) * test j x g = zonal j (x:ℍ).re * test j 1 g} :=
    isClosed_eq (continuous_const.mul (test_cont j x)) (continuous_const.mul (test_cont j 1))
  have incl : (polynomialFunctions interval : Set C(interval, ℝ)) ⊆
      {g | ((j:ℝ)+1) * test j x g = zonal j (x:ℍ).re * test j 1 g} := by
    rw [polynomialFunctions_coe]
    rintro _ ⟨P,rfl⟩
    change ((j:ℝ)+1) * test j x (P.toContinuousMapOn interval) =
      zonal j (x:ℍ).re * test j 1 (P.toContinuousMapOn interval)
    rw [test_poly, test_poly, show ((1:Sphere):ℍ).re = 1 by rfl, zonal_pole]
    ring
  exact closure_minimal incl h (continuousMap_mem_polynomialFunctions_closure _ _ f)

theorem project (j : ℕ) (x : Sphere) (F : ℝ → ℝ) (hF : Continuous F) :
    ((j:ℝ)+1) * (∫ z, F (cosine x z) * zonal j (z:ℍ).re ∂haarS) =
      zonal j (x:ℍ).re * (∫ z, F (z:ℍ).re * zonal j (z:ℍ).re ∂haarS) := by
  have nz (r : interval) : (r:ℝ) ≠ 0 := ne_of_gt ((Real.exp_pos _).trans_le r.property.1)
  let f : C(interval, ℝ) :=
    ⟨fun r => F (log (r:ℝ) + 1) / (r:ℝ),
      (hF.comp ((continuous_subtype_val.log nz).add continuous_const)).div
        continuous_subtype_val nz⟩
  have he (y z : Sphere) : f (coord y z) * (coord y z:ℝ) = F (cosine y z) := by
    dsimp only [f, ContinuousMap.coe_mk]
    rw [div_mul_cancel₀ _ (nz _)]
    simp only [coord, Real.log_exp, sub_add_cancel]
  have e := test_projection j x f
  simp only [test, he, pole] at e
  exact e

end
end Theory.Cylinder
