import math.SourceReconstruction

/-!
# Register calibration from the actual one-bit readout

The recorded effects are built by appending one bit at a time. No
agreement with matrix entries is postulated. The first measurement
selects the pole, which is fixed by both port conventions. The tensor
product rule then identifies all diagonal readings, even on correlated
preparations. A6 is used only to group the recorded outcomes.
-/
namespace Theory
noncomputable section
open StateCount Laboratory Reconstruction QuantumTheory ManyTables ManyBitPauli
open CompleteReadouts
open scoped TensorProduct

namespace FiniteRecords
open Set Matrix PairTables ThreeDimensions TwoBits BitCoords QuantumReadings QuantumCone
open QubitFromModel PairFromModel Products
open scoped Matrix.Norms.Elementwise

variable {F : ℕ → System}

theorem pole_fixed (J : PairWigner.Chart) (k : ℕ) (v : Coord 2 → ℝ) :
    SiteAxes.axis J k v (Sum.inl ()) = v (Sum.inl ()) := by
  unfold SiteAxes.axis
  split
  · rfl
  · change (aboutPole (!![1,0;0,-1] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v) (Sum.inl ()) = _
    simp [Matrix.mulVec,dotProduct,aboutPole,Fintype.sum_sum_type]

/-- Equality on simple tensors is enough to identify the linear
reading on the entire span of joint preparations. -/
theorem split_read (T : Tables F) (b : Sites F) (n : ℕ) (i : Bits (n+2))
    (e : Module.Dual ℝ (F (size n)).Space) (f : Module.Dual ℝ (F 2).Space)
    (left : ∀ x, e x = (matrix T b n x (Fin.init i) (Fin.init i)).re)
    (right : ∀ y, f y = ((b (n+1) y).val (i (Fin.last _)) (i (Fin.last _))).re)
    (z : (F (size (n+1))).Space) :
    f (slice ((lastTable T n).table z) e) = (matrix T b (n+1) z i i).re := by
  let A := lastTable T n
  let U := LinearEquiv.ofBijective A.table ⟨System.injective _ A.separates,A.onto⟩
  let r := RegisterReadout.output (matrix T b (n+1)) i
  have eq : TensorProduct.dualDistrib ℝ _ _ (e ⊗ₜ[ℝ] f) = r ∘ₗ U.symm.toLinearMap := by
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have fact : A.table (U.symm (x ⊗ₜ[ℝ] y)) = x ⊗ₜ[ℝ] y := U.apply_symm_apply _
    change e x * f y = (matrix T b (n+1) (U.symm (x ⊗ₜ[ℝ] y)) i i).re
    have im : (matrix T b n x (Fin.init i) (Fin.init i)).im = 0 := by
      have h := congrArg Complex.im ((matrix_hermitian T b x).apply (Fin.init i) (Fin.init i))
      simp at h
      linarith
    rw [split_entry T b fact,left,right,Complex.mul_re,im,zero_mul,sub_zero]
  rw [← ProductLimits.read,eq]
  change r (U.symm (U z)) = r z
  exact congrArg r (U.symm_apply_apply z)
end FiniteRecords
end
end Theory
