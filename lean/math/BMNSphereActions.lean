import math.BMNSphereSymbol

/-!
# Canonical normalization of the two intensities
-/
namespace Theory.PlaneWave.Sphere
noncomputable section
set_option autoImplicit false

open Real
open scoped RealInnerProductSpace

def changePair (p q : Pair) (r : ℝ) : Pair :=
  ⟨p.a+r*q.a,p.b+r*q.b,p.φ+r*q.φ,p.ψ+r*q.ψ⟩

def variation (p q : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :=
  (√w)⁻¹ • (q.a • radial (p.left w n t σ) + (p.a*q.φ) • along (p.left w n t σ) +
    (q.b • radial (p.right w n t σ) + (p.b*q.ψ) • along (p.right w n t σ)))

theorem phase_shift (p q : Pair) (w : ℝ) (n : ℕ) (t σ : ℝ) :
    HasDerivAt (fun r => field (changePair p q r) w n t σ)
      (variation p q w n t σ) 0 := by
  have lin (a b : ℝ) : HasDerivAt (fun r : ℝ => a+r*b) b 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const b).const_add a)
  have l := ((lin p.φ q.φ).const_add (w*t+n*σ))
  have r := ((lin p.ψ q.ψ).const_add (w*t-n*σ))
  have u := (lin p.a q.a).smul (radial_deriv l)
  have v := (lin p.b q.b).smul (radial_deriv r)
  apply ((u.add v).const_smul (√w)⁻¹).congr_deriv
  simp only [zero_mul,add_zero,variation,Pair.left,Pair.right]
  module

theorem cross_dot (x y : ℝ) : ⟪along x,radial y⟫ = sin (y-x) := by
  simp [radial,along,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,axis,EuclideanSpace.inner_single_left,sin_sub]
  ring

theorem one_form {w : ℝ} (hw : 0 < w) (p q : Pair) (n : ℕ) (t σ : ℝ) :
    let θ := (↑(2*n):ℝ)*σ+(p.φ-p.ψ)
    ⟪momentum p w n t σ,variation p q w n t σ⟫ =
      (p.a^2*q.φ+p.b^2*q.ψ) + p.a*p.b*(q.φ+q.ψ)*cos θ +
      (p.b*q.a-p.a*q.b)*sin θ := by
  have e : p.left w n t σ - p.right w n t σ = (↑(2*n):ℝ)*σ+(p.φ-p.ψ) := by
    unfold Pair.left Pair.right
    push_cast
    ring
  have e' : p.right w n t σ - p.left w n t σ = -((↑(2*n):ℝ)*σ+(p.φ-p.ψ)) :=
    (neg_sub _ _).symm.trans (congrArg Neg.neg e)
  simp only [momentum,variation,real_inner_smul_left,real_inner_smul_right,inner_add_left,
    inner_add_right,cross_dot,along_dot,sub_self,cos_zero,sin_zero,e,e',cos_neg,sin_neg]
  have a := sqrt_pos.mpr hw
  field_simp
  rw [sq_sqrt hw.le]
  ring


theorem phase_mean {k : ℕ} (hk : 0 < k) (A B C d : ℝ) :
    mean (fun σ => A + B*cos ((k:ℝ)*σ+d) + C*sin ((k:ℝ)*σ+d)) = A := by
  have e (σ : ℝ) : sin ((k:ℝ)*σ+d) = cos ((k:ℝ)*σ+(d-π/2)) := by
    rw [← add_sub_assoc,cos_sub_pi_div_two]
  have a : Continuous (fun _ : ℝ => A) := continuous_const
  have b : Continuous (fun σ : ℝ => B*cos ((k:ℝ)*σ+d)) := by fun_prop
  have c : Continuous (fun σ : ℝ => C*cos ((k:ℝ)*σ+(d-π/2))) := by fun_prop
  have m : Continuous (fun σ : ℝ => A+B*cos ((k:ℝ)*σ+d)) := a.add b
  simp_rw [e]
  rw [mean,intervalIntegral.integral_add (m.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    harmonic hk,harmonic hk,intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

/-- The canonical one-form for every variation of the amplitudes and
phases. The squared amplitudes are conjugate to the phases. -/
theorem action_coordinates {w : ℝ} (hw : 0 < w) (p q : Pair) {n : ℕ}
    (hn : 0 < n) (t : ℝ) :
    mean (fun σ => ⟪momentum p w n t σ,variation p q w n t σ⟫) =
      p.a^2*q.φ + p.b^2*q.ψ := by
  simp_rw [one_form hw]
  exact phase_mean (by omega : 0 < 2*n) _ _ _ _

end
end Theory.PlaneWave.Sphere
