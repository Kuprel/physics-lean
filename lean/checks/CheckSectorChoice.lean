import checks.CheckSectorTest

/-!
# Reconstructing with another character of the same phase family

Keep the correlation functions, phase measure, tokens and field spaces.
Change the Hilbert space, vacuum theory, continuation and character.
This lemma makes no assertion about changing a perturbative calibration.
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

def choose : Hierarchy C :=
  { T with
    H := (P.phaseTheory i).1
    theory := (P.phaseTheory i).2
    selected := i
    continuation := fun {n} v z x =>
      (P.source i).wave n z x (fun j => T.toLabel (v j).1 (v j).2) }

theorem acts (h : T.Reconstructed) :
    ∃ (a : T.Tag) (f : YangMills.TestFunction), (phase P i).fields.field (T.toLabel a.1 a.2) f ≠ 0 := by
  obtain ⟨a,f,j⟩ := h.acts
  refine ⟨a,(P.source i).faithful _ ?_⟩
  intro e
  apply j
  rw [e,map_zero]
  rfl

theorem reconstructed (h : T.Reconstructed) : (choose P i).Reconstructed where
  axioms := (P.source i).axioms
  faithful := (P.source i).faithful
  injective := h.injective
  acts := acts P i h
  covers := h.covers
  represents := h.represents
  normalized := h.normalized
  fullSupport := h.fullSupport
  permutation := h.permutation
  smooth := h.smooth
  characterContinuity := h.characterContinuity
  mixture := h.mixture
  analytic := fun {n} v x =>
    (P.source i).holomorphic n (fun j => T.toLabel (v j).1 (v j).2) x
  root := fun {n} => (P.source i).euclidean n
  boundary := by
    intro n v y u f
    let a := fun j => T.toLabel (v j).1 (v j).2
    obtain ⟨q,b,e⟩ := (P.source i).tensor n a f
    have k := (P.source i).boundary n a y u q
    simp_rw [b,e] at k
    exact k

theorem tables (a : TableLaws T) : TableLaws (choose P i) :=
  ⟨a.filtration,a.unitInGrade,a.multilinear,a.empty,a.unit⟩

end
end WilsonPublicCheck.Sector

#print axioms WilsonPublicCheck.Sector.choose
#print axioms WilsonPublicCheck.Sector.acts
#print axioms WilsonPublicCheck.Sector.reconstructed
#print axioms WilsonPublicCheck.Sector.tables
