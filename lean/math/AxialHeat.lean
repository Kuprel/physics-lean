import math.AxialTransport

/-!
# The local heat coefficient

At base point zero write the radial-gauge fundamental solution as

  (4πt)⁻² exp(−|x|²/(4t)) (1 + t p(t,x)).

The normalized heat equation and regularity at t = 0 are inputs.
Neither a traced coefficient nor a zero-mode count is supplied. Limits
are one-sided in the heat time. The calculation can be centered at
any point by translating the external field.
-/
namespace Theory.Axial
open QEDScattering (SpinMatrix Four)
open Set Filter
open scoped Topology Matrix.Norms.Operator Real
noncomputable section

def rate (p : ℝ → Field) (t : ℝ) (x : Four) :=
  deriv (fun s => p s x) t

structure Heat (q : ℝ) (F : Four → Form) where
  A : Connection
  smooth : ∀ i, Differentiable ℝ (A i)
  curl : ∀ x i j, curvature A x i j = -Complex.I * (q:ℂ) * F x i j
  radial : ∀ x, ∑ i, (x i:ℂ) * A i x = 0
  p : ℝ → Field
  space : ∀ t, ContDiff ℝ 2 (p t)
  time : ∀ x, ContDiff ℝ 1 (fun t => p t x)
  gradient : ∀ x, ContinuousAt (fun t => fderiv ℝ (p t) x x) 0
  laplacian : ∀ x, ContinuousAt (fun t => heatOp A q F (p t) x) 0
  equation : ∀ x, ∀ᶠ t in 𝓝[>] (0:ℝ),
    p t x + fderiv ℝ (p t) x x = heatOp A q F (fun _ => 1) x +
      t • (heatOp A q F (p t) x - rate p t x)

namespace Heat
variable {q : ℝ} {F : Four → Form} (H : Heat q F)

def diagonal (t : ℝ) : SpinMatrix :=
  ((4*π*t)^2)⁻¹ • ((1:SpinMatrix) + t • H.p t 0)

theorem rhs (x : Four) :
    Tendsto (fun t => heatOp H.A q F (H.p t) x - rate H.p t x) (𝓝[>] 0)
      (𝓝 (heatOp H.A q F (H.p 0) x - rate H.p 0 x)) := by
  have hd : Continuous (fun t => rate H.p t x) :=
    (H.time x).continuous_deriv le_rfl
  exact ((H.laplacian x).sub hd.continuousAt).continuousWithinAt

theorem first : Transport H.A q F (H.p 0) := by
  intro x
  have ht : Tendsto (fun t => H.p t x + fderiv ℝ (H.p t) x x) (𝓝[>] 0)
      (𝓝 (H.p 0 x + fderiv ℝ (H.p 0) x x)) :=
    ((H.time x).continuous.continuousAt.add (H.gradient x)).continuousWithinAt
  have hz : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := (hz.smul (H.rhs x)).const_add (heatOp H.A q F (fun _ => 1) x)
  rw [zero_smul, add_zero] at h
  exact tendsto_nhds_unique (ht.congr' (H.equation x)) h

theorem slope :
    Tendsto (fun t : ℝ => t⁻¹ • (H.p t 0 - H.p 0 0)) (𝓝[>] 0)
      (𝓝 (rate H.p 0 0)) := by
  have h := ((H.time 0).differentiable one_ne_zero 0).hasDerivAt.tendsto_slope_zero
  simpa only [zero_add,rate] using! h.mono_left (nhdsGT_le_nhdsNE 0)

theorem second :
    rate H.p 0 0 + rate H.p 0 0 = heatOp H.A q F (H.p 0) 0 := by
  have e := H.first 0
  rw [map_zero,add_zero] at e
  apply eq_sub_iff_add_eq.mp
  apply tendsto_nhds_unique_of_eventuallyEq H.slope (H.rhs 0)
  filter_upwards [H.equation 0,self_mem_nhdsWithin] with t h ht
  rw [map_zero,add_zero,← e] at h
  rw [h,add_sub_cancel_left, inv_smul_smul₀ (show 0 < t from ht).ne']

theorem traced :
    grade (rate H.p 0 0) = Complex.ofReal (4*q^2*pf (F 0)) := by
  have e := congrArg grade H.second
  rw [map_add, graded_heat H.smooth (H.space 0) H.first] at e
  push_cast at e ⊢
  linear_combination e / 2

theorem local_index :
    Tendsto (fun t => grade (H.diagonal t)) (𝓝[>] 0)
      (𝓝 (Complex.ofReal (q^2/(4*π^2) * pf (F 0)))) := by
  let L := grade.restrictScalars ℝ
  have he := (L.continuous.continuousAt.tendsto.comp H.slope).const_mul
    ((4*(π:ℂ))^2)⁻¹
  change Tendsto (fun t : ℝ => ((4*(π:ℂ))^2)⁻¹ *
    L (t⁻¹ • (H.p t 0 - H.p 0 0))) _ (𝓝 (_ * grade (rate H.p 0 0))) at he
  rw [H.traced] at he
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlim : ((4*(π:ℂ))^2)⁻¹ * Complex.ofReal (4*q^2*pf (F 0)) =
      Complex.ofReal (q^2/(4*π^2) * pf (F 0)) := by
    push_cast
    field_simp
  rw [hlim] at he
  apply he.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have h₀ : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'
  have hZ := radial_grade H.smooth (H.space 0) H.first 0
  change _ * grade _ = grade _
  have hs (r : ℝ) (M : SpinMatrix) : grade (r • M) = (r:ℂ) * grade M := by
    exact ((grade.restrictScalars ℝ).map_smul r M).trans Complex.real_smul
  simp only [diagonal,hs,map_add,map_sub,grade_one,hZ,
    zero_add,sub_zero]
  push_cast
  field_simp

end Heat
end
end Theory.Axial
