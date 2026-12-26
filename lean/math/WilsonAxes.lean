import Mathlib
import math.Irreducible

/-!
# Changing a Euclidean coordinate axis
-/

set_option autoImplicit false

namespace Theory.WilsonAxes
noncomputable section
open Matrix Submodule
open scoped InnerProductSpace

abbrev Vec (ι : Type*) := EuclideanSpace ℝ ι
abbrev Frame (ι : Type*) [Fintype ι] [DecidableEq ι] := ↥(Matrix.unitaryGroup ι ℝ)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def axis (i : ι) : Vec ι := EuclideanSpace.single i 1

@[simp] theorem axis_norm (i : ι) : ‖axis i‖ = 1 := by simp [axis]

@[simp] theorem axis_dot (i : ι) (v : Vec ι) : ⟪axis i,v⟫_ℝ = v i := by
  simp [axis,EuclideanSpace.inner_single_left]

@[simp] theorem dot_axis (i : ι) (v : Vec ι) : ⟪v,axis i⟫_ℝ = v i := by
  rw [real_inner_comm,axis_dot]

omit [Fintype ι] in
theorem axis_multiple (i : ι) (t : ℝ) : t • axis i = EuclideanSpace.single i t := by
  ext j
  by_cases h : j = i <;> simp [axis,h]

def rot (R : Frame ι) : Vec ι →ₗ[ℝ] Vec ι := R.val.toEuclideanLin

theorem product (A B : Matrix ι ι ℝ) (v : Vec ι) :
    toEuclideanLin (A*B) v = toEuclideanLin A (toEuclideanLin B v) := by
  simp only [toEuclideanLin,toLpLin_apply,mulVec_mulVec]

theorem identity_apply (x : Vec ι) : toEuclideanLin (1 : Matrix ι ι ℝ) x = x := by
  rw [toEuclideanLin,toLpLin_apply,one_mulVec,WithLp.toLp_ofLp]

theorem rot_inner (R : Frame ι) (x y : Vec ι) : ⟪rot R x, rot R y⟫_ℝ = ⟪x,y⟫_ℝ := by
  have e : R.valᴴ * R.val = 1 := mem_unitaryGroup_iff'.mp R.property
  rw [rot,← LinearMap.adjoint_inner_right,← toEuclideanLin_conjTranspose_eq_adjoint,
    ← product,e,identity_apply]

@[simp] theorem rot_norm (R : Frame ι) (x : Vec ι) : ‖rot R x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℝ),rot_inner,← norm_eq_sqrt_re_inner (𝕜 := ℝ)]

@[simp] theorem rot_dist (R : Frame ι) (x y : Vec ι) :
    ‖rot R x - rot R y‖ = ‖x-y‖ := by rw [← map_sub,rot_norm]

theorem turn (i : ι) {v : Vec ι} (hv : ‖v‖ = 1) :
    ∃ R : Frame ι, rot R v = axis i ∧ ∀ x, rot R x i = ⟪v,x⟫_ℝ := by
  let L := (ℝ ∙ (v - axis i))ᗮ.reflection
  let M : Matrix ι ι ℝ := toEuclideanLin.symm L.toLinearEquiv.toLinearMap
  have e : toEuclideanLin M = L.toLinearEquiv.toLinearMap := LinearEquiv.apply_symm_apply ..
  have h : M ∈ Matrix.unitaryGroup ι ℝ := by
    apply mem_unitaryGroup_iff'.mpr
    change Mᴴ * M = 1
    apply toEuclideanLin.injective
    ext x : 1
    rw [product,toEuclideanLin_conjTranspose_eq_adjoint,e,identity_apply]
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    exact L.inner_map_map y x
  let R : Frame ι := ⟨M,h⟩
  have a : rot R v = axis i := by
    change toEuclideanLin M v = _
    rw [e]
    exact reflection_sub (hv.trans (axis_norm i).symm)
  refine ⟨R,a,fun x => ?_⟩
  rw [← rot_inner R v x,a,axis_dot]

/-- Two parallel rays have a common transversal in a frame where
both rays still recede in the positive coordinate direction. -/
theorem transversal (i : ι) (x y : Vec ι) :
    ∃ (R : Frame ι) (d s : ℝ), 0 ≤ d ∧ 0 ≤ s ∧ 0 < rot R (axis i) i ∧
      ∀ r : ℝ, rot R (y + (r+d) • axis i) =
        rot R (x + r • axis i) + s • axis i := by
  let d : ℝ := |x i - y i| + 1
  let w := y - x + d • axis i
  have p : 0 < w i := by
    have u : axis i i = 1 := by simp [axis]
    dsimp only [w,d]
    rw [PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,u]
    linarith [le_abs_self (x i - y i)]
  have b : 0 < ‖w‖ := norm_pos_iff.mpr (fun e => by rw [e] at p; exact lt_irrefl _ p)
  have n : ‖‖w‖⁻¹ • w‖ = 1 := by rw [norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ b.ne']
  obtain ⟨R,h,a⟩ := turn i n
  refine ⟨R,d,‖w‖,by dsimp [d]; positivity,b.le,?_,?_⟩
  · rw [a,dot_axis,PiLp.smul_apply,smul_eq_mul]
    exact mul_pos (inv_pos.mpr b) p
  intro r
  have e : ‖w‖ • axis i = rot R w := by rw [← h,← map_smul,smul_inv_smul₀ b.ne']
  rw [e,← map_add]
  congr 1
  dsimp only [w]
  rw [add_smul]
  abel


theorem recession (R : Frame ι) (i : ι) (x : Vec ι) (h : 0 < rot R (axis i) i) :
    Filter.Tendsto (fun r : ℝ => rot R (x + r • axis i) i) Filter.atTop Filter.atTop := by
  simp only [map_add,map_smul,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  exact Filter.tendsto_atTop_add_const_left _ _ (Filter.Tendsto.atTop_mul_const h Filter.tendsto_id)


end
end Theory.WilsonAxes
