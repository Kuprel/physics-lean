import math.TimeVectors
import math.CrossDerivative

/-!
# Analyticity of scalar moments at sharp times

Within the ordered tube the scalar moment is jointly continuous in
the complex times and in all the spatial profiles. Its partial time
derivatives remain continuous in these variables and holomorphic along
each complex line. No bound on a spatial derivative of an arbitrary
profile is used.
-/
namespace Theory.SharpAnalytic
open TimeGaps (Points sequence gaps)
open SectionDecay (Profiles Times)
open SliceMaps (Spatial)
open HeatWords (domain)

open Filter Topology Complex
open scoped InnerProductSpace
noncomputable section
variable {k : ℕ} {t : ℝ}

def tube (k : ℕ) := {z : Points k | gaps 0 z ∈ domain (Fin k)}

theorem linear (k : ℕ) : Differentiable ℂ (fun z : Points k => gaps 0 z) := by
  refine differentiable_pi.mpr fun i => ?_
  unfold gaps TimeGaps.previous
  split_ifs <;> fun_prop

theorem opened : IsOpen (tube k) := FiniteTube.open_domain.preimage (linear k).continuous

variable {z : Points k}

def change (z : Points k) (i : Fin k) (w : ℂ) := Function.update z i (z i+w)

@[simp] theorem change_zero (z : Points k) (i : Fin k) : change z i 0 = z := by
  simp [change]

theorem change_diff (i : Fin k) :
    Differentiable ℂ (fun x : Points k × ℂ => change x.1 i x.2) := by
  refine differentiable_pi.mpr fun j => ?_
  by_cases h : j = i
  · subst j; simp only [change,Function.update_self]; fun_prop
  simp only [change,Function.update_of_ne h]
  fun_prop

end
end Theory.SharpAnalytic
