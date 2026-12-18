import math.WavePolarizations

/-!
# Two transverse traceless polarizations and their spin under axial rotations
-/
namespace Theory.TensorWaves
noncomputable section
open Matrix ResidualGauge WavePolarizations
open scoped Real

/-- Coordinates in a spatial frame adapted to a nonzero wave vector.
The temporal component is independent of the spatial magnitude. -/
def axis (w p : ℝ) : ResidualGauge.Vector := ![w,0,0,p]

def mode (a b : ℝ) := block a b (-a) 0 0 0

theorem tensor_iff (w : ℝ) {p : ℝ} (hp : p ≠ 0) (U : Tensor) :
    TT (axis w p) U ↔ U = mode (U 1 1) (U 1 2) := by
  refine ⟨fun h => along_axis rfl rfl hp h,fun h => ?_⟩
  suffices TT (axis w p) (mode (U 1 1) (U 1 2)) from h.symm ▸ this
  exact (equations ..).mpr (by simp [axis])

def polarization (w p : ℝ) (hp : p ≠ 0) :
    {U // TT (axis w p) U} ≃ ℝ × ℝ where
  toFun U := (U.val 1 1,U.val 1 2)
  invFun z := ⟨mode z.1 z.2,(equations ..).mpr (by simp [axis])⟩
  left_inv U := Subtype.ext (((tensor_iff w hp U.val).mp U.property).symm)
  right_inv z := rfl

theorem mode_norm (a b : ℝ) :
    ∑ i, ∑ j, (mode a b i j)^2 = 2*(a^2+b^2) := by
  simp [mode,block,Fin.sum_univ_four]
  ring

abbrev Plane := Matrix (Fin 2) (Fin 2) ℝ

def plane (a b : ℝ) : Plane := !![a,b;b,-a]
def rotation (θ : ℝ) : Plane :=
  !![Real.cos θ,-Real.sin θ;Real.sin θ,Real.cos θ]

theorem axial_rotation (θ : ℝ) :
    rotation θ * (rotation θ)ᵀ = 1 ∧ (rotation θ).det = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotation,Matrix.mul_apply,Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq θ]
  simp [rotation,Matrix.det_fin_two]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem rotated (θ a b : ℝ) :
    rotation θ * plane a b * (rotation θ)ᵀ =
    plane (Real.cos (2*θ)*a - Real.sin (2*θ)*b)
      (Real.sin (2*θ)*a + Real.cos (2*θ)*b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [plane,rotation,Matrix.mul_apply,Fin.sum_univ_two,
    Real.cos_two_mul',Real.sin_two_mul] <;> ring

/-- The two complex coordinates on the complexified polarization plane. -/
def circular (a b : ℂ) (σ : Fin 2) : ℂ :=
  if σ = 0 then a + Complex.I*b else a - Complex.I*b

theorem invert (a b : ℂ) :
    (circular a b 0 + circular a b 1)/2 = a ∧
    (circular a b 0 - circular a b 1)/(2*Complex.I) = b := by
  simp [circular]
  field_simp
  ring

theorem independent (z : Fin 2 → ℂ) :
    ∃! u : ℂ × ℂ, circular u.1 u.2 = z := by
  refine ⟨((z 0 + z 1)/2,(z 0 - z 1)/(2*Complex.I)),?_,?_⟩
  · ext i
    fin_cases i <;> simp [circular] <;> field_simp <;> ring
  rintro ⟨a,b⟩ h
  change circular a b = z at h
  rw [← h,(invert a b).1,(invert a b).2]

def helicity (σ : Fin 2) : ℝ := if σ = 0 then 2 else -2

theorem double_angle (a b : ℂ) (θ : ℝ) (σ : Fin 2) :
    circular (Real.cos (2*θ)*a - Real.sin (2*θ)*b)
      (Real.sin (2*θ)*a + Real.cos (2*θ)*b) σ =
    Complex.exp ((↑(helicity σ * θ) : ℂ) * Complex.I) * circular a b σ := by
  rw [Complex.exp_ofReal_mul_I]
  fin_cases σ <;> simp [circular,helicity,neg_mul,Real.sin_neg,Real.cos_neg] <;>
    linear_combination -b * Complex.I_sq * Complex.sin (2*θ)


abbrev Momentum := EuclideanSpace ℝ (Fin 3)

/-- Any momentum admits adapted coordinates. A reversal of orientation
only interchanges the two helicity labels. -/
theorem adapted (k : Momentum) :
    ∃ R : Momentum ≃ₗᵢ[ℝ] Momentum, R k = EuclideanSpace.single 2 ‖k‖ := by
  have e : ‖k‖ = ‖(EuclideanSpace.single 2 ‖k‖ : Momentum)‖ := by
    simp
  exact ⟨_,Submodule.reflection_sub e⟩

def read (U : Tensor) : Plane := of fun i j => U i.castSucc.succ j.castSucc.succ

theorem read_mode (a b) : read (mode a b) = plane a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

def component (U : Plane) := circular (U 0 0) (U 0 1)

theorem component_plane (a b) : component (plane a b) = circular a b := rfl

theorem spin_two {k : Momentum} (hk : k ≠ 0) (w : ℝ)
    {U} (h : TT (axis w ‖k‖) U) (θ : ℝ) (σ : Fin 2) :
    component (rotation θ * read U * (rotation θ)ᵀ) σ =
      Complex.exp ((↑(helicity σ * θ) : ℂ) * Complex.I) * component (read U) σ := by
  rw [(tensor_iff w (norm_ne_zero_iff.mpr hk) U).mp h,read_mode,rotated]
  rw [component_plane,component_plane]
  simpa only [Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul] using double_angle (U 1 1) (U 1 2) θ σ


end
end Theory.TensorWaves
