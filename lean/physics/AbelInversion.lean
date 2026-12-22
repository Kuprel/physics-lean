import math.AbelInversion
import physics.MassUnique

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

theorem unique (r : MassUV.Law F μ) {ν : Measure ℝ} (s : MassUV.Law F ν) : μ = ν :=
  MassUV.unique r s zero_lt_one (Eventually.of_forall fun _ => rfl)

variable (b : triples F) (h : Tendsto F atTop (𝓝 0))
include b h

theorem triples.canonical :
    ∃! μ, MassUV.Law F μ := by
  obtain ⟨μ,r⟩ := triples.measure b h
  have a := triples.inversion b h r
  exact ⟨μ,a,fun _ k => unique k a⟩

theorem triples.iff_reading :
    MassUV.Law F μ ↔ LaplaceTests.Represents (reading F) μ := by
  refine ⟨fun v => ?_,triples.inversion b h⟩
  obtain ⟨ν,r⟩ := triples.measure b h
  rwa [unique v (triples.inversion b h r)]

end
end Theory.RadialTrace
