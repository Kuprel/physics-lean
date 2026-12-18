import math.RegisterCalibration
import math.ReconstructionInputs

/-!
# Register calibration from outcome probabilities

The laboratory records a normalized list of probabilities. Agreement on
product probes fixes the real diagonal of the reconstructed matrix on
the whole state span. Summing those probabilities fixes the weight.
-/
namespace Theory.RegisterReadout
noncomputable section
open StateCount ManyTables ManyBitPauli RegisterCalibration
open Reconstruction WeightedReachability

variable {F : ℕ → StateCount.System} (T : Tables F) (b : Sites F) {n : ℕ}

local notation "E" => StateCount.System.Space (F (size n))
local notation "M" => Register (n+1)

def output (C : E →ₗ[ℝ] M) (i : Bits (n+1)) : Module.Dual ℝ E :=
  Complex.reCLM.toLinearMap.comp ((Matrix.entryLinearMap ℝ ℂ i i).comp C)

/-- No agreement on unobserved matrix entries is required. -/
theorem diagonal (C : E →ₗ[ℝ] M)
    (agree : Products T b (n := n) fun x =>
      ∀ i, (C x i i).re = (matrix T b n x i i).re) (x : E) (i : Bits (n+1)) :
    (C x i i).re = (matrix T b n x i i).re := by
  have eq : output C i = output (matrix T b n) i :=
    scalar_ext T b (n := n) (fun a ha x hx => agree a ha x hx i)
  exact LinearMap.congr_fun eq x

theorem total (w : Apart.Weight (F (size n))) (C : E →ₗ[ℝ] M)
    (norm : ∀ x ∈ Apart.base w, ∑ i, (C x i i).re = 1)
    (agree : Products T b (n := n) fun x =>
      ∀ i, (C x i i).re = (matrix T b n x i i).re) :
    w.total = weight T b n := by
  apply LinearMap.ext_on (base_spans w)
  intro x hx
  change w.total x = (matrix T b n x).trace.re
  rw [hx.2,← norm x hx,Matrix.trace,Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => diagonal T b C agree x i
end
end Theory.RegisterReadout
