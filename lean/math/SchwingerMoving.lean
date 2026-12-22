import math.SchwingerParameters

/-!
# The joint boundary in three times and four spatial displacements

Take the supremum over the closed interval of common depths. Continuity
and homogeneity in the four profiles turn polynomial translation costs
into a single integrable bound for each joint Schwartz test.
-/
namespace Theory.SchwingerMoving
open Filter Topology MeasureTheory
open ChainFields (sources)
open SchwingerParameters
open FiniteIdentity (Distribution Represents)
open SchwartzSlice (slice)

noncomputable section
variable {t : ℝ} (a : Setup)

abbrev Space := Fin 4 → ℝ
abbrev Test := MixedTesting.Test (Fin 4) (Fin 3)
abbrev Joint := Test →L[ℂ] ℂ

def move (f : Probes a.width) (x : Space) : Probes a.width :=
  fun i => MovingChains.move (x i) (f i)

theorem continuous (f : Probes a.width) : Continuous (move a f) := by
  refine continuous_pi fun i => Continuous.subtype_mk ?_ _
  exact (SchwartzMoves.orbit (f i).val).comp (continuous_const.prodMk (continuous_apply i))

theorem slow (f : Probes a.width) : MixedTesting.Slow (move a f) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_pi_nhds.mp (MovingChains.slow (fun _ : Unit => i) (fun _ => f i)) ()

end
end Theory.SchwingerMoving
