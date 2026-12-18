import math.EinsteinJetIdentity

/-!
# The Einstein response is a linear symmetric bilinear-form-valued map

Construct the tensor on all covectors from the component formula.
On the spanning square jets its value is a polarized Gram determinant,
so the invariance calculation contains no coordinate sums.
-/
namespace Theory.Lovelock
noncomputable section

def asTensor (T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) : Tensor :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp T).toContinuousLinearMap

theorem asTensor_apply (T : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (x y : V) :
    asTensor T x y = T x y := rfl

def frameMetric : Tensor :=
  asTensor (LinearMap.mk₂ ℝ innerM inner_add inner_smul inner_add_right inner_smul_right)

theorem frameMetric_apply (x y : V) : frameMetric x y = innerM x y := rfl

theorem tensor_ext_axes {T S : Tensor}
    (h : ∀ i j, T (axis i) (axis j) = S (axis i) (axis j)) : T = S := by
  ext x y
  rw [← axis_sum x,← axis_sum y]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,h]

def tensorOf (B : Matrix4) : Tensor :=
  asTensor (LinearMap.mk₂ ℝ (fun x y : V => ∑ i, ∑ j, x i * y j * B i j)
    (by intros; simp [add_mul,Finset.sum_add_distrib])
    (by intros; simp [mul_assoc,Finset.mul_sum])
    (by intros; simp [mul_add,add_mul,Finset.sum_add_distrib])
    (by intros; simp [mul_left_comm,mul_assoc,Finset.mul_sum]))

theorem tensorOf_axes (B : Matrix4) (i j : Idx) : tensorOf B (axis i) (axis j) = B i j := by
  change ∑ a, ∑ b, axis i a * axis j b * B a b = B i j
  simp [axis,Pi.single_apply,ite_mul,mul_ite]

def raisedEinstein (q : Jet) : Tensor :=
  tensorOf fun i j => sign i * sign j * einstein q i j

theorem raised_axes (q : Jet) (i j : Idx) :
    raisedEinstein q (axis i) (axis j) = sign i * sign j * einstein q i j :=
  tensorOf_axes _ i j

def response : Response :=
  LinearMap.toContinuousLinearMap
    { toFun := raisedEinstein
      map_add' := by
        intro q r
        apply tensor_ext_axes
        intro i j
        simp [raised_axes,einstein_add,mul_add]
      map_smul' := by
        intro t q
        apply tensor_ext_axes
        intro i j
        simp [raised_axes,einstein_smul]
        ring }

theorem response_axes (q : Jet) (i j : Idx) :
    response q (axis i) (axis j) = sign i * sign j * einstein q i j :=
  raised_axes q i j

theorem response_symm (q : Jet) (x y : V) : response q x y = response q y x := by
  have h : response q = (response q).flip := by
    apply tensor_ext_axes
    intro i j
    rw [ContinuousLinearMap.flip_apply,response_axes,response_axes,jet_symmetry q i j,
      mul_comm (sign i)]
  exact congrArg (fun T : Tensor => T x y) h

def polarized (v w x y : V) : ℝ :=
  (innerM x y * (innerM v v * innerM w w - (innerM v w)^2) +
   (innerM x v * innerM y w + innerM y v * innerM x w) * innerM v w -
    innerM x v * innerM y v * innerM w w - innerM x w * innerM y w * innerM v v) / 2

def gramTensor (v w : V) : Tensor :=
  asTensor (LinearMap.mk₂ ℝ (polarized v w)
    (by intros; simp only [polarized,inner_add]; ring)
    (by intros; simp only [polarized,inner_smul,smul_eq_mul]; ring)
    (by intros; simp only [polarized,inner_add,inner_add_right]; ring)
    (by intros; simp only [polarized,inner_smul,inner_smul_right,smul_eq_mul]; ring))

theorem gramTensor_apply (v w x y : V) : gramTensor v w x y = polarized v w x y := rfl

theorem response_square (v w : V) : response (square v w) = gramTensor v w := by
  apply tensor_ext_axes
  intro i j
  rw [response_axes,gramTensor_apply]
  have h := gram_polar v w i j
  apply mul_left_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)
  rw [← h]
  simp only [gram,polarized,inner_add,inner_add_right,inner_comm (axis j) (axis i)]
  ring

theorem response_lorentz_square {L : V →ₗ[ℝ] V} (h : Lorentz L) (v w x y : V) :
    response (square (L v) (L w)) (L x) (L y) = response (square v w) x y := by
  unfold Lorentz at h
  simp only [response_square,gramTensor_apply,polarized,h]

end
end Theory.Lovelock
