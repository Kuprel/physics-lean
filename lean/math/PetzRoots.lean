import math.RelativeEntropy

/-!
# Square roots and inverses on supports

The inverse square root acts by zero on the kernel. All identities below
are valid for singular positive matrices.
-/
namespace Theory.Petz
open Matrix RelativeEntropy
open scoped ComplexOrder MatrixOrder
noncomputable section

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {ρ σ : Matrix n n ℂ}

def root (T : Matrix n n ℂ) := cfc Real.sqrt T

def inverseRoot (T : Matrix n n ℂ) := cfc (fun x => (Real.sqrt x)⁻¹) T

def projection (T : Matrix n n ℂ) := root T * inverseRoot T

@[simp] theorem root_star (T : Matrix n n ℂ) : (root T)ᴴ = root T :=
  (IsSelfAdjoint.cfc (f := Real.sqrt) (a := T))

@[simp] theorem inverseRoot_star (T : Matrix n n ℂ) : (inverseRoot T)ᴴ = inverseRoot T :=
  (IsSelfAdjoint.cfc (f := fun x => (Real.sqrt x)⁻¹) (a := T))

theorem root_sq (h : ρ.PosSemidef) : root ρ * root ρ = ρ := by
  have e : CFC.sqrt ρ = root ρ := by
    rw [CFC.sqrt_eq_real_sqrt ρ h.nonneg,cfcₙ_eq_cfc]
    rfl
  rw [← e]
  exact CFC.sqrt_mul_sqrt_self ρ h.nonneg

theorem inv_root (T : Matrix n n ℂ) : inverseRoot T * root T = projection T :=
  (cfc_commute_cfc _ _ T).eq

@[simp] theorem projection_star (T : Matrix n n ℂ) : (projection T)ᴴ = projection T := by
  rw [projection,conjTranspose_mul,root_star,inverseRoot_star,inv_root,projection]

theorem projection_root (T : Matrix n n ℂ) : projection T * root T = root T := by
  have cf (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ T) :=
    (Matrix.finite_real_spectrum (A := T)).continuousOn _
  unfold projection root inverseRoot
  rw [← cfc_mul _ _ _ (cf _) (cf _),← cfc_mul _ _ _ (cf _) (cf _)]
  apply cfc_congr
  intro x _
  by_cases hx : Real.sqrt x = 0
  · simp [hx]
  simp [hx]

theorem root_projection (T : Matrix n n ℂ) : root T * projection T = root T := by
  simpa only [conjTranspose_mul,root_star,projection_star] using
    congrArg conjTranspose (projection_root T)

theorem projection_sq (T : Matrix n n ℂ) : projection T * projection T = projection T := by
  change projection T * (root T * inverseRoot T) = _
  rw [← Matrix.mul_assoc,projection_root,projection]

theorem projection_mul (h : ρ.PosSemidef) : projection ρ * ρ = ρ := by
  calc
    _ = projection ρ * (root ρ * root ρ) := by rw [root_sq h]
    _ = ρ := by rw [← Matrix.mul_assoc,projection_root,root_sq h]

theorem mul_projection (h : ρ.PosSemidef) : ρ * projection ρ = ρ := by
  simpa only [conjTranspose_mul,h.isHermitian.eq,projection_star] using
    congrArg conjTranspose (projection_mul h)

theorem inverse_sandwich (h : ρ.PosSemidef) :
    inverseRoot ρ * ρ * inverseRoot ρ = projection ρ := by
  calc
    _ = inverseRoot ρ * (root ρ * root ρ) * inverseRoot ρ := by rw [root_sq h]
    _ = _ := by rw [← Matrix.mul_assoc,inv_root,projection_root,projection]

theorem mul_inv (h : ρ.PosSemidef) : ρ * inverseRoot ρ = root ρ := by
  calc
    _ = root ρ * root ρ * inverseRoot ρ := by rw [root_sq h]
    _ = _ := (Matrix.mul_assoc _ _ _).trans (root_projection ρ)

theorem inv_mul (h : ρ.PosSemidef) : inverseRoot ρ * ρ = root ρ := by
  simpa only [conjTranspose_mul,inverseRoot_star,h.isHermitian.eq,root_star] using
    congrArg conjTranspose (mul_inv h)

omit [Fintype m] [DecidableEq m] in
theorem vanish_of_support (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : Supported ρ σ) {X : Matrix n m ℂ} (e : σ * X = 0) : ρ * X = 0 := by
  ext i j
  have col : σ *ᵥ (fun k => X k j) = 0 := funext fun k => congrArg (fun T => T k j) e
  exact congrFun ((supported_iff_kernel hρ hσ).mp hs _ col) i

theorem support_mul (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : Supported ρ σ) : ρ * projection σ = ρ := by
  have z : σ * (1 - projection σ) = 0 := by rw [mul_sub,Matrix.mul_one,mul_projection hσ,sub_self]
  have e := vanish_of_support hρ hσ hs z
  rwa [mul_sub,Matrix.mul_one,sub_eq_zero,eq_comm] at e

theorem support_root (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hs : Supported ρ σ) : root ρ * projection σ = root ρ := by
  rw [← inv_mul hρ,Matrix.mul_assoc,support_mul hρ hσ hs]

end
end Theory.Petz
