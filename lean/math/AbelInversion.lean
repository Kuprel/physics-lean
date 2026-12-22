import math.AbelMixture
import math.MassIntervals
import math.MassTail
import math.MassPoint

/-!
# A unique invariant-mass measure from three spatial rows

The Laplace measure of the last spatial integral reproduces the
original radial function at every positive separation. Uniqueness
follows already from the positive integer samples.
-/
namespace Theory.RadialTrace
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology

variable {F : ℝ → ℝ} {μ : Measure ℝ}

theorem samples (a : MassUV.Law F μ) : MassProfile.Represents F μ :=
  ⟨a.support,fun n => a.integrable _ (by positivity),fun n => a.value _ (by positivity)⟩

variable (b : triples F) (h : Tendsto F atTop (𝓝 0))
include b h

theorem triples.inversion (r : LaplaceTests.Represents (reading F) μ) : MassUV.Law F μ := by
  have c := triples.profile b h
  refine ⟨MassLaplace.supported.mpr r.support,integrable_kernel r,fun _ p => ?_⟩
  refine injective c (mixture_profile r) (fun _ q => triples.finite c b q)
    (fun _ q => (mixture_line r q).1) ?_ p
  intro t q
  rw [(mixture_line r q).2,reading]
  field_simp

end
end Theory.RadialTrace
