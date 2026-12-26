import math.NullRaySpace
import math.NullProbeBoost
import math.CutStateInvariance

/-!
# Right algebra of the regulated fields

At a point strictly to the right of the displaced cut the shifted
Gaussian smearing is in the closed real subspace. Hence each regulated
Weyl operator, and a product of two such operators, belongs to the
right algebra once its transverse disk stays on one side of the rim.
-/
namespace Theory.NullStress
noncomputable section
open MeasureTheory Filter Topology Set Complex
open scoped InnerProductSpace ComplexConjugate Real NNReal ENNReal

open LightFront ScalarPlane
open scoped ClosedSubmodule

open RelativeGraph

theorem probe_shift (C D : Cut) (ℏ : ℝ) (z : ℂ) (w a b : ℝ) (n : ℕ)
    (h : ∀ p ∈ window z n, D.height p = C.height p + b) :
    probe C ℏ z w a n = probe D ℏ z (w-b) a n := by
  classical
  apply Lp.ext
  filter_upwards [probe_ae C ℏ z w a n,probe_ae D ℏ z (w-b) a n] with p i j
  rw [i,j]
  by_cases k : p.2 ∈ window z n
  · rw [ite_eq_left k,ite_eq_left k,h _ k,show C.height p.2 + b + (w-b) = C.height p.2 + w by ring]
  rw [ite_eq_right k,ite_eq_right k]

end
end Theory.NullStress
