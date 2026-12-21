import math.JointShellTime

/-!
# Two derivatives in a spatial direction

The phase oscillates at a rate equal to the chosen component of
momentum. The square of that component enters with a minus sign.
-/
namespace Theory.JointShell
noncomputable section
set_option autoImplicit false

open Set Filter Topology MeasureTheory Real
open scoped InnerProductSpace Classical

variable {X : Type} [MeasurableSpace X] {D : Data X} {μ : Measure ℝ} {F : ℝ → ℝ}
  {k n : ℕ} {s t : ℝ} {w : X → ℝ}

def axis (i : Fin 3) : Vec := EuclideanSpace.single i 1

theorem coord (x : Vec) (i : Fin 3) : ⟪x,axis i⟫_ℝ = x i := by
  simp [axis,EuclideanSpace.inner_single_right]

theorem Data.coord_meas (D : Data X) (i : Fin 3) : Measurable fun z => D.P z i := by
  have e := D.momentum
  fun_prop

theorem Power.space (a : Power D k w) (i : Fin 3) :
    Power D (k+1) (fun z => w z * D.P z i) := by
  apply a.mul (D.coord_meas i)
  filter_upwards [D.cone] with z h
  rw [← Real.norm_eq_abs]
  exact ((D.P z).norm_apply_le i).trans h

def wave (D : Data X) (w : X → ℝ) (f : ℝ → ℝ) (t : ℝ) (x : Vec)
    (i : Fin 3) (s : ℝ) :=
  lap D (fun z => w z * f (⟪D.P z,x⟫_ℝ + s * D.P z i)) t

theorem wave_deriv (a : Power D k w) (q : 0 < t) (x : Vec) (i : Fin 3) (s : ℝ)
    {f g : ℝ → ℝ} (c : Continuous f) (d : Continuous g)
    (u : ∀ y, |f y| ≤ 1) (v : ∀ y, |g y| ≤ 1) (h : ∀ y, HasDerivAt f (g y) y) :
    HasDerivAt (wave D w f t x i) (wave D (fun z => w z * D.P z i) g t x i s) s := by
  have m := D.momentum
  have e := D.energy
  have b := a.meas
  have j (r : ℝ) := (a.space i).test (f:=fun z => g (⟪D.P z,x⟫_ℝ + r * D.P z i))
    (by fun_prop) (fun _ => v _)
  have l := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun r z => w z * f (⟪D.P z,x⟫_ℝ + r * D.P z i) * exp (-t*D.E z))
    (F':=fun r z => w z * D.P z i * g (⟪D.P z,x⟫_ℝ + r * D.P z i) * exp (-t*D.E z))
    (univ_mem (f:=𝓝 s)) (Eventually.of_forall fun _ => by fun_prop)
    ((a.test (f:=fun z => f (⟪D.P z,x⟫_ℝ + s * D.P z i)) (by fun_prop)
      (fun _ => u _)).finite q) ((j s).finite q).aestronglyMeasurable
    (by
      filter_upwards [(a.space i).bound] with z h
      intro r _
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (abs_nonneg _) (v _)).trans h)
        (exp_pos _).le)
    (D.finite_at (k+1) q)
    (by
      filter_upwards with z
      intro r _
      have y := ((hasDerivAt_id' r).mul_const (D.P z i)).const_add ⟪D.P z,x⟫_ℝ
      refine ((((h _).comp r y).const_mul (w z)).mul_const _).congr_deriv ?_
      ring)
  exact l.2

theorem space_second (a : Power D k w) (q : 0 < t) (x : Vec) (i : Fin 3) :
    deriv (deriv fun s : ℝ => response D w t (x+s • axis i)) 0 =
    -response D (fun z => w z * (D.P z i)^2) t x := by
  have l : (fun s : ℝ => response D w t (x+s • axis i)) = wave D w cos t x i := by
    funext s
    simp only [response,lap,phase,wave,inner_add_right,real_inner_smul_right,coord]
  have r : deriv (wave D w cos t x i) = wave D (fun z => w z * D.P z i)
      (fun y => -sin y) t x i := by
    funext u
    exact (wave_deriv a q x i u continuous_cos continuous_sin.neg abs_cos_le_one
      (fun y => by rw [Pi.neg_apply,abs_neg]; exact abs_sin_le_one _) hasDerivAt_cos).deriv
  have d := wave_deriv (a.space i) q x i 0 (f:=fun y => -sin y) (g:=fun y => -cos y)
    continuous_sin.neg continuous_cos.neg (fun y => by rw [abs_neg]; exact abs_sin_le_one _)
    (fun y => by rw [abs_neg]; exact abs_cos_le_one _) (fun y => (hasDerivAt_sin y).neg)
  rw [l,r,d.deriv,wave,response,lap,lap,← integral_neg]
  apply integral_congr_ae
  filter_upwards with z
  simp only [phase,zero_mul,add_zero]
  ring

end
end Theory.JointShell
