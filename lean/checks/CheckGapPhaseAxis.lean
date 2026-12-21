import checks.CheckGapPhaseHeat
import checks.CheckWardExpansion

/-!
# Identification of the point reading before taking the phase average

Keep the Euclidean positions fixed in every phase. A positive
separation supplies the continuity in the character.
-/
namespace WilsonPublicCheck.Charge
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Stress
variable (U : Insertion T) (P : Phases T) (i : T.Character)

open Trace Sparse
open Reflected.EuclideanData (along_time along_eq)

def labels (U : Insertion T) : Fin 2 → T.Tag := fun _ => ⟨4,U.val⟩

def axisPair (r : ℝ) :=
  (T.correlation (some i) (labels U) (points (0,WilsonTime.along r))).re

theorem along_site (r : ℝ) : site 0 r = WilsonTime.along r := by
  apply PiLp.ext
  intro k
  induction k using Fin.lastCases with
  | last => exact (site_time _ _).trans (along_time r).symm
  | cast k =>
    rw [show site 0 r k.castSucc = 0 from
      congrArg (fun v : Space => v k) (site_space 0 r)]
    have k' : k.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last k
    simp [WilsonTime.along,k']

theorem axis_order {r : ℝ} (p : 0 < r) :
    StrictMono fun j => time (points (0,WilsonTime.along r) j) := by
  simpa only [site_origin,along_site r] using Stress.ordered p 0 0

theorem phase_origin {r : ℝ} (p : 0 < r) :
    kernel U P i r (0,0) = axisPair U i r := by
  let x := points (0,WilsonTime.along r)
  have t (j : Fin 2) : time (x j) = r * stepTime 1 j := by
    fin_cases j
    · exact (mul_zero r).symm
    exact (along_time r).trans (mul_one _).symm
  have a : imaginaryTimes x = complexShift r (stepTime 1) (points (0,0)) := by
    funext j
    have k : time (points (0,0) j) = 0 := by fin_cases j <;> rfl
    change (time (x j):ℂ)*Complex.I = (time (points (0,0) j):ℂ) + _
    rw [k,t,Complex.ofReal_zero,zero_add]
  have b : spatialPoints x = spatialPoints (points (0,0)) := by
    funext j
    fin_cases j
    · rfl
    change spatial (WilsonTime.along r) = spatial 0
    rw [← along_site,site_space]
    rfl
  rw [axisPair,← (P.source i).euclidean _ _ _ (axis_order p),a,b]
  rfl

theorem axis_positive (h : T.Reconstructed) (rP : Phases T) :
    LaplaceTests.Positive (axisPair U i) :=
  (positive_point U rP i h 0).congr fun _ p => phase_origin U rP i p

theorem axis_continuous (h : T.Reconstructed) {r : ℝ} (p : 0 < r) :
    Continuous fun j => axisPair U j r :=
  Complex.continuous_re.comp (h.characterContinuity (labels U) _
    (strict_separated (axis_order p)))

theorem axis_mixture (h : T.Reconstructed) {r : ℝ} (p : 0 < r) :
    (∫ j, axisPair U j r ∂T.phaseMeasure) =
      (T.correlation none (labels U) (points (0,WilsonTime.along r))).re := by
  let := h.normalized
  have b := strict_separated (axis_order p)
  rw [← h.mixture _ _ b]
  exact integral_re ((h.characterContinuity (labels U) _ b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))

end
end WilsonPublicCheck.Charge

#print axioms WilsonPublicCheck.Charge.labels
#print axioms WilsonPublicCheck.Charge.axisPair
#print axioms WilsonPublicCheck.Charge.along_site
#print axioms WilsonPublicCheck.Charge.axis_order
#print axioms WilsonPublicCheck.Charge.phase_origin
#print axioms WilsonPublicCheck.Charge.axis_positive
#print axioms WilsonPublicCheck.Charge.axis_continuous
#print axioms WilsonPublicCheck.Charge.axis_mixture
