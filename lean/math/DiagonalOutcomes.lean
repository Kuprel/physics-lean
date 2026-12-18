import math.JointOutcomes
import math.LaboratoryPairs

namespace Theory.JointOutcomes
noncomputable section
open Set StateCount Laboratory Reconstruction LaboratoryPairs Products
open CompleteReadouts WeightedTables
open scoped TensorProduct

variable {F : ℕ → StateCount.System} {T : Tomography F} {L : Labs T}
    (D : Dynamics L) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)

def table (L : Labs T) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (e : Module.Dual ℝ (F a).Space) (f : Module.Dual ℝ (F b).Space) :
    (F (a*b)).Space →ₗ[ℝ] Matrix Outcome Outcome ℂ :=
  (Matrix.diagonalLinearMap _ ℝ ℂ).comp (LinearMap.pi fun i : Outcome =>
    Complex.ofRealCLM.toLinearMap.comp
      (TensorProduct.dualDistrib ℝ _ _
        (answer (L.tests a).total e i.1 ⊗ₜ[ℝ] answer (L.tests b).total f i.2) ∘ₗ
        (T a b ha hb).table))

theorem diagonal (L : Labs T) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (e f z) (i : Outcome) :
    (table L ha hb e f z i i).re = answer (L.tests b).total f i.2
      (slice ((T a b ha hb).table z) (answer (L.tests a).total e i.1)) := by
  change (Matrix.diagonal (fun j : Outcome =>
    (TensorProduct.dualDistrib ℝ _ _
      (answer (L.tests a).total e j.1 ⊗ₜ[ℝ] answer (L.tests b).total f j.2)
        ((T a b ha hb).table z) : ℂ)) i i).re = _
  rw [Matrix.diagonal_apply_eq,Complex.ofReal_re,ProductLimits.read]

end
end Theory.JointOutcomes
