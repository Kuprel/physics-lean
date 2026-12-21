import checks.CheckSectorChoice
import checks.CheckSectorMean

/-!
# The reconstructed phase family after a change of vacuum

The identity label and the trace are Hermitian in each phase. Thus
subtracting the new real trace expectation preserves Hermiticity.
-/
namespace WilsonPublicCheck.Sector
noncomputable section
set_option autoImplicit false
open Theory YangMills Hierarchy Reconstruction MeasureTheory Set Filter Topology
open scoped Classical InnerProductSpace SchwartzMap
variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}

open Charge (phase)
open Trace (complexify complexify_eq)
variable (P : Phases T) (i : T.Character)

theorem new_center (h : T.Reconstructed) (j : T.Character) :
    (phase P j).adjointLabel ((choose P i).toLabel 4 (choose P i).centeredTrace) =
      (choose P i).toLabel 4 (choose P i).centeredTrace := by
  change (phase P j).adjointLabel (T.toLabel 4
    (T.stressTrace - traceMean i • T.unitAtFour)) = T.toLabel 4
    (T.stressTrace - traceMean i • T.unitAtFour)
  rw [map_sub,map_smul,map_sub,map_smulₛₗ,(P.source j).traceAdjoint,unit_fixed]
  change _ - star (traceMean i) • _ = _
  rw [mean_fixed P i h]

def source (h : T.Reconstructed) (j : T.Character) :
    PhaseSource (choose P i) j (P.phaseTheory j).1 (phase P j) where
  axioms := (P.source j).axioms
  faithful := (P.source j).faithful
  translations := (P.source j).translations
  commonAdjoint := (P.source j).commonAdjoint.trans (P.source i).commonAdjoint.symm
  unitOperator := (P.source j).unitOperator
  stressAdjoint := (P.source j).stressAdjoint
  traceAdjoint := (P.source j).traceAdjoint
  centeredAdjoint := new_center P i h j
  wave := (P.source j).wave
  surface := (P.source j).surface
  continuous := (P.source j).continuous
  holomorphic := (P.source j).holomorphic
  euclidean := (P.source j).euclidean
  sliceGrowth := (P.source j).sliceGrowth
  integrable := (P.source j).integrable
  boundary := (P.source j).boundary
  tensor := (P.source j).tensor

def family (h : T.Reconstructed) : Phases (choose P i) where
  phaseTheory := P.phaseTheory
  continuedStress := fun j => by
    have k := P.continuedStress j
    exact ⟨k.symmetric,k.tensor,k.conserved,k.implements⟩
  source := source P i h
  selectedTheory := rfl
  selectedTube := fun _ _ _ _ _ => rfl
  characterContinuity := P.characterContinuity

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.new_center
#print axioms WilsonPublicCheck.Sector.source
#print axioms WilsonPublicCheck.Sector.family
